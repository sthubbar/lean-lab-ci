/-
Schoenfeld 1976, Math. Comp. 30, p. 340: "A direct calculation shows that (6.18) holds for
2,657 ≤ x < 2,659". This file splits that direct calculation.

* The one numerical input is the value of the logarithmic integral at 2657,
  `li 2657 ≅ 399.5968`: a MEDIUM numerical LEAF, stated as an enclosure.
* Everything else is PROVED here: `π x = 384` on the range by a kernel computation,
  the increment `li x - li 2657 ≤ (x - 2657) / 7.87`, the bounds `log x ≥ 7.87` and
  `√x ≥ 51.5`, and the final inequality `|π x - li x| < √x log x / (8π)`.

Schoenfeld's `π` is `primeCount` and his `li` is the principal value `liPV`.

AI wrote this Lean code, Claude, ROUTE BURST S70 burst-20261122, unit direct_2657.
Binary Goldbach is OPEN.

Update, OMOS DeepSeek V4.1 Flash, unit BS2022GRH/SchoenfeldFiniteS70: the leaf
`liPV_2657_encl` is PROVED here. The pieces are transplanted, as `private` lemmas, from
`LeanLab.BS2022GRH.SchoenfeldLiS76` (which proves the same enclosure and cannot be imported,
since it imports this file), with two changes forced by the ban on new definitions: the
polynomial minorant `Pmin_S114` and the difference function `dC_S114` are written out inline.
`li 2 ≤ 1.046` is `LeanLab.BS2022GRH.LiTwo.liPV_two_le_1046`, hence the one added import.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV
import LeanLab.BS2022GRH.BrentRangeS63
import LeanLab.BS2022GRH.LiTwo

namespace LeanLab.BS2022GRH.SchoenfeldFiniteS70
open Real MeasureTheory intervalIntegral Set
open LeanLab.BS2022GRH.PaperInputs148

noncomputable section


/-! ### The pieces of `li 2657`, transplanted from `SchoenfeldLiS76`

`liPV_two_ge` (`1.045 ≤ li 2`, with its whole chain of lemmas), the piece estimate
`li_piece_S114p` for `∫ dt / log t`, and the two series lemmas it uses. They are `private` here
so that the public interface of this file does not change. -/

/-- `1 / log t` is interval integrable on `[u, v]` when `2 ≤ u, v`. -/
private lemma ii_inv_log {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume u v := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      rw [Set.mem_uIcc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have : (1 : ℝ) < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact (Real.log_pos this).ne'

/-- Additivity of `∫ dt / log t` over adjacent intervals in `[2, ∞)`. -/
private lemma split {a b c : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (∫ t in a..c, 1 / log t) = (∫ t in a..b, 1 / log t) + ∫ t in b..c, 1 / log t :=
  (intervalIntegral.integral_add_adjacent_intervals (ii_inv_log ha hb) (ii_inv_log hb hc)).symm


/-- `log t ≤ 2 (t - 1) / (t + 1)` for `0 < t ≤ 1`, by monotonicity on `(0, ∞)` of
`log x - 2 (x - 1) / (x + 1)`, whose derivative is `(x - 1)^2 / (x (x + 1)^2)`. This is
`SchoenfeldLiS76.log_le_two_S114` with its difference function written out inline, since a new
`def` is not permitted here. -/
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

private lemma exp_upper_S114p {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u / (n.succ : ℝ) ≤ 1 / 2) :
    exp u ≤ (∑ m ∈ Finset.range n, u ^ m / m.factorial) + u ^ n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := (u : ℂ)) (n := n)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]; exact hn)
  have e : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range n, (u : ℂ) ^ m / (m.factorial : ℂ)
      = ((exp u - ∑ m ∈ Finset.range n, u ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu] at h
  have := (abs_le.mp h).2
  linarith


private lemma G_hasDerivAt_S114p (N : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => log (log x) +
        ∑ k ∈ Finset.range N, (log x) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ((∑ m ∈ Finset.range (N + 1), (log t) ^ m / m.factorial) / (t * log t)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have hL : HasDerivAt log t⁻¹ t := Real.hasDerivAt_log ht0
  have h1 : HasDerivAt (fun x => log (log x)) ((log t)⁻¹ * t⁻¹) t :=
    (Real.hasDerivAt_log hl.ne').comp t hL
  have h2 : HasDerivAt (fun x => ∑ k ∈ Finset.range N,
      (log x) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      (∑ k ∈ Finset.range N, ((↑(k + 1) : ℝ) * (log t) ^ k * t⁻¹) /
        ((k + 1) * ((k + 1).factorial : ℝ))) t := by
    apply HasDerivAt.fun_sum
    intro k _
    have := (hL.pow (k + 1)).div_const ((k + 1) * ((k + 1).factorial : ℝ))
    simpa using this
  refine (h1.add h2).congr_deriv ?_
  rw [Finset.sum_range_succ', add_div, Finset.sum_div]
  have hs : ∀ k ∈ Finset.range N, ((↑(k + 1) : ℝ) * (log t) ^ k * t⁻¹) /
        ((k + 1) * ((k + 1).factorial : ℝ)) =
      (log t) ^ (k + 1) / ((k + 1).factorial : ℝ) / (t * log t) := by
    intro k _
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hs]
  field_simp
  ring


/-- Reusable: for `1 < a ≤ b`, `log b ≤ U`, `U / (N + 2) ≤ 1 / 2`, with
`G x = log (log x) + ∑_{k < N} (log x)^(k+1) / ((k+1) (k+1)!)`:
`G b - G a ≤ ∫_a^b dt / log t ≤ G b - G a + (b - a) * (2 U^N / ((N+1)! a))`. -/
private lemma li_piece_S114p (N : ℕ) {a b U : ℝ} (ha : 1 < a) (hab : a ≤ b) (hU : log b ≤ U)
    (hUN : U / ((N + 1 : ℕ).succ : ℝ) ≤ 1 / 2) :
    ((log (log b) + ∑ k ∈ Finset.range N, (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))))
      ≤ ∫ t in a..b, 1 / log t ∧
    ∫ t in a..b, 1 / log t ≤
    ((log (log b) + ∑ k ∈ Finset.range N, (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))))
      + (b - a) * (2 * U ^ N / (((N + 1).factorial : ℝ) * a)) := by
  set g : ℝ → ℝ := fun t => (∑ m ∈ Finset.range (N + 1), (log t) ^ m / m.factorial) / (t * log t)
    with hg
  have hpos : ∀ t ∈ Icc a b, 1 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hcont : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.div
    · apply continuousOn_finsetSum
      intro m _
      apply ContinuousOn.div_const
      apply ContinuousOn.pow
      exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · apply ContinuousOn.mul continuousOn_id
      exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · intro t ht
      have h1 := hpos t ht
      exact (mul_pos (by linarith) (Real.log_pos h1)).ne'
  have hgi : IntervalIntegrable g volume a b :=
    (hcont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hFTC : ∫ t in a..b, g t =
      ((log (log b) + ∑ k ∈ Finset.range N,
          (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hgi
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact G_hasDerivAt_S114p N (hpos t ht)
  have hfi : IntervalIntegrable (fun t => 1 / log t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · intro t ht; exact (Real.log_pos (hpos t ht)).ne'
  -- pointwise
  have hpt : ∀ t ∈ Icc a b, g t ≤ 1 / log t ∧
      1 / log t ≤ g t + 2 * U ^ N / (((N + 1).factorial : ℝ) * a) := by
    intro t ht
    have h1 := hpos t ht
    have ht0 : 0 < t := by linarith
    have hu : 0 < log t := Real.log_pos h1
    have hub : log t ≤ U := (Real.log_le_log ht0 ht.2).trans hU
    have het : exp (log t) = t := Real.exp_log ht0
    set u := log t
    set S := ∑ m ∈ Finset.range (N + 1), u ^ m / m.factorial
    have hS : S ≤ t := het ▸ Real.sum_le_exp_of_nonneg hu.le (N + 1)
    have hS2 : t ≤ S + u ^ (N + 1) / ((N + 1).factorial : ℝ) * 2 :=
      het ▸ exp_upper_S114p hu.le (le_trans (by gcongr) hUN)
    have htu : 0 < t * u := mul_pos ht0 hu
    have hgt : g t = S / (t * u) := rfl
    have hf : 0 < ((N + 1).factorial : ℝ) := by positivity
    rw [hgt]
    constructor
    · rw [div_le_div_iff₀ htu hu]; nlinarith
    · have hUu : u ^ N ≤ U ^ N := pow_le_pow_left₀ hu.le hub N
      have hU0 : 0 ≤ U := hu.le.trans hub
      have key : 1 / u ≤ S / (t * u) + 2 * u ^ N / (((N + 1).factorial : ℝ) * t) := by
        rw [show S / (t * u) + 2 * u ^ N / (((N + 1).factorial : ℝ) * t)
            = (S + u ^ (N + 1) / ((N + 1).factorial : ℝ) * 2) / (t * u) by
              field_simp; ring]
        rw [div_le_div_iff₀ hu htu]; nlinarith
      have h3 : 2 * u ^ N / (((N + 1).factorial : ℝ) * t) ≤
          2 * U ^ N / (((N + 1).factorial : ℝ) * a) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left ht.1 hf.le
      linarith
  constructor
  · rw [← hFTC]
    exact intervalIntegral.integral_mono_on hab hgi hfi (fun t ht => (hpt t ht).1)
  · have hci : IntervalIntegrable (fun t => g t + 2 * U ^ N / (((N + 1).factorial : ℝ) * a))
        volume a b := hgi.add intervalIntegrable_const
    have := intervalIntegral.integral_mono_on hab hfi hci (fun t ht => (hpt t ht).2)
    rw [intervalIntegral.integral_add hgi intervalIntegrable_const, hFTC,
      intervalIntegral.integral_const, smul_eq_mul] at this
    exact this


/-- Series enclosure of `-log (1 - x)` for `0 ≤ x < 1`. -/
private lemma neglog_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ -log (1 - x) ∧
    -log (1 - x) ≤ (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg h0] at h
  have h2 := abs_le.mp h
  constructor <;> linarith [h2.1, h2.2]


/-- Monotonicity of the li series sum `∑ x^(k+1) / ((k+1) (k+1)!)` for `0 ≤ x`. -/
private lemma liS_mono (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) ≤
    ∑ k ∈ Finset.range N, y ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  apply Finset.sum_le_sum
  intro k _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ hx hxy _


/-! ### Enclosures of `log 2`, `log 2657`, `log (log 2657)`, `log (log 2)`

`log 2` is Mathlib's `log_two_gt_d9` / `log_two_lt_d9`. Every other logarithm is reached from an
explicit rational through the series `neglog_one_sub` above: `log 2657 = 11 log 2 - log (2048/2657)`
with `2048/2657 = 1 - 609/2657`, `log (log 2657) = 3 log 2 + log (1 - x)` with
`1 - x = log 2657 / 8`, and `log (log 2) = log (1 - y)` with `y = 1 - log 2`. -/

/-- `log 2` to 10 digits, `0.6931471805 ≤ log 2 ≤ 0.6931471806`, from the series
`log 2 = -log (1 - 1/2)` at `n = 40` terms (tail `2⁻⁴¹`). Mathlib's `log_two_lt_d9` is only good
to `0.6931471808`, which is not enough for `log 2657` below. -/
private lemma log_two_encl : (0.6931471805 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.6931471806 := by
  obtain ⟨h1, h2⟩ := neglog_one_sub (x := 1 / 2) (by norm_num) (by norm_num) 40
  have e : -log (1 - (1 / 2 : ℝ)) = log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    simp
  have hs1 : (0.6931471805 : ℝ) ≤
      (∑ i ∈ Finset.range 40, ((1 : ℝ) / 2) ^ (i + 1) / (i + 1)) -
        ((1 : ℝ) / 2) ^ (40 + 1) / (1 - 1 / 2) := by
    norm_num [Finset.sum_range_succ]
  have hs2 : (∑ i ∈ Finset.range 40, ((1 : ℝ) / 2) ^ (i + 1) / (i + 1)) +
      ((1 : ℝ) / 2) ^ (40 + 1) / (1 - 1 / 2) ≤ 0.6931471806 := by
    norm_num [Finset.sum_range_succ]
  rw [e] at h1 h2
  constructor <;> linarith

/-- `log 2657` to 9 digits: `7.8849529425 ≤ log 2657 ≤ 7.884952949`. -/
private lemma log_2657_encl : (7.8849529425 : ℝ) ≤ log 2657 ∧ log 2657 ≤ 7.884952949 := by
  obtain ⟨hL1, hL2⟩ := log_two_encl
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]; norm_num
  have hq : log (2657 : ℝ) - log 2048 = -log (1 - 609 / 2657) := by
    rw [show (1 : ℝ) - 609 / 2657 = 2048 / 2657 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 609 / 2657) (by norm_num) (by norm_num) 14
  have hq3 : (0.2603339592 : ℝ) ≤
      (∑ i ∈ Finset.range 14, (609 / 2657 : ℝ) ^ (i + 1) / (i + 1)) -
        (609 / 2657 : ℝ) ^ (14 + 1) / (1 - 609 / 2657) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 14, (609 / 2657 : ℝ) ^ (i + 1) / (i + 1)) +
      (609 / 2657 : ℝ) ^ (14 + 1) / (1 - 609 / 2657) ≤ 0.2603339600 := by
    norm_num [Finset.sum_range_succ]
  constructor <;> linarith

/-- `log (log 2657)` to 7 digits: `2.0649562 ≤ log (log 2657) ≤ 2.0649563`. -/
private lemma loglog_2657_encl : (2.0649562 : ℝ) ≤ log (log 2657) ∧
    log (log 2657) ≤ 2.0649563 := by
  obtain ⟨hb1, hb2⟩ := log_2657_encl
  obtain ⟨ha1, ha2⟩ := log_two_encl
  have hy0 : (0 : ℝ) < 7.8849529425 := by norm_num
  have hp3 : (0 : ℝ) < log (2657 : ℝ) := by linarith
  have e0 : log (7.8849529425 : ℝ) = 3 * log 2 + log (1 - 0.0143808821875) := by
    rw [show (7.8849529425 : ℝ) = 8 * (1 - 0.0143808821875) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow]
    norm_num
  have e1 : log (7.884952949 : ℝ) = 3 * log 2 + log (1 - 0.014380881375) := by
    rw [show (7.884952949 : ℝ) = 8 * (1 - 0.014380881375) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow]
    norm_num
  obtain ⟨hn1, hn2⟩ := neglog_one_sub (x := 0.0143808821875) (by norm_num) (by norm_num) 8
  obtain ⟨hn3, hn4⟩ := neglog_one_sub (x := 0.014380881375) (by norm_num) (by norm_num) 8
  have hs2 : (∑ i ∈ Finset.range 8, (0.0143808821875 : ℝ) ^ (i + 1) / (i + 1)) +
      (0.0143808821875 : ℝ) ^ (8 + 1) / (1 - 0.0143808821875) ≤ 0.0144852893 := by
    norm_num [Finset.sum_range_succ]
  have hs3 : (0.0144852884 : ℝ) ≤
      (∑ i ∈ Finset.range 8, (0.014380881375 : ℝ) ^ (i + 1) / (i + 1)) -
        (0.014380881375 : ℝ) ^ (8 + 1) / (1 - 0.014380881375) := by
    norm_num [Finset.sum_range_succ]
  constructor
  · have h := Real.log_le_log hy0 hb1
    rw [e0] at h
    linarith
  · have h := Real.log_le_log hp3 hb2
    rw [e1] at h
    linarith

/-- `log (log 2)` to 7 digits: `-0.3665130 ≤ log (log 2) ≤ -0.3665129`. -/
private lemma loglog_2_encl : (-0.3665130 : ℝ) ≤ log (log 2) ∧ log (log 2) ≤ -0.3665129 := by
  obtain ⟨ha1, ha2⟩ := log_two_encl
  have hp1 : (0 : ℝ) < 0.6931471805 := by norm_num
  have hp2 : (0 : ℝ) < log 2 := by linarith
  have e0 : log (0.6931471805 : ℝ) = log (1 - 0.3068528195) := by norm_num
  have e1 : log (0.6931471806 : ℝ) = log (1 - 0.3068528194) := by norm_num
  obtain ⟨hn1, hn2⟩ := neglog_one_sub (x := 0.3068528195) (by norm_num) (by norm_num) 20
  obtain ⟨hn3, hn4⟩ := neglog_one_sub (x := 0.3068528194) (by norm_num) (by norm_num) 20
  have hs2 : (∑ i ∈ Finset.range 20, (0.3068528195 : ℝ) ^ (i + 1) / (i + 1)) +
      (0.3068528195 : ℝ) ^ (20 + 1) / (1 - 0.3068528195) ≤ 0.36651293 := by
    norm_num [Finset.sum_range_succ]
  have hs3 : (0.36651292 : ℝ) ≤
      (∑ i ∈ Finset.range 20, (0.3068528194 : ℝ) ^ (i + 1) / (i + 1)) -
        (0.3068528194 : ℝ) ^ (20 + 1) / (1 - 0.3068528194) := by
    norm_num [Finset.sum_range_succ]
  constructor
  · have h := Real.log_le_log hp1 ha1
    rw [e0] at h
    linarith
  · have h := Real.log_le_log hp2 ha2
    rw [e1] at h
    linarith

/-! ### The degree-40 series at the four enclosures

`∑_{k<40} y^(k+1) / ((k+1) (k+1)!)` at `y = 7.8849529425`, `7.884952949`, `0.6931471803`,
`0.6931471806`; all four are exact rational evaluations. -/

private lemma S40_y_lo : (396.9546439 : ℝ) ≤
    ∑ k ∈ Finset.range 40, (7.8849529425 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma S40_y_hi :
    ∑ k ∈ Finset.range 40, (7.884952949 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) ≤
      (396.9546462 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma S40_a_lo : (0.83446103 : ℝ) ≤
    ∑ k ∈ Finset.range 40, (0.6931471803 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma S40_a_hi :
    ∑ k ∈ Finset.range 40, (0.6931471806 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) ≤
      (0.83446104 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The piece error `(2657 - 2) * (2 * 7.89^40 / (41! * 2))` is below `10⁻⁹`. -/
private lemma piece_error_40 :
    ((2657 : ℝ) - 2) * (2 * (7.89 : ℝ) ^ 40 / (((40 + 1).factorial : ℝ) * 2)) ≤ 0.000000001 := by
  norm_num [Nat.factorial]

/-- PROVED here (was LEAF): Schoenfeld 1976 p. 340, the value of `li 2657` behind "A direct
calculation shows that (6.18) holds for 2,657 ≤ x < 2,659". `li 2657 ≅ 399.596817`, and the bound
`1.045 ≤ li 2 ≤ 1.046` and `∫₂²⁶⁵⁷ dt / log t = 398.55165...` give it: the integral is the piece
estimate `li_piece_S114p` at `N = 40`, `U = 7.89`, whose error term is below `10⁻⁹` on this
range. -/
theorem liPV_2657_encl : 399.59 ≤ liPV 2657 ∧ liPV 2657 ≤ 399.61 := by
  obtain ⟨hb1, hb2⟩ := log_2657_encl
  obtain ⟨ha1, ha2⟩ := log_two_encl
  obtain ⟨hL1, hL2⟩ := loglog_2657_encl
  obtain ⟨hM1, hM2⟩ := loglog_2_encl
  have hp3 : (0 : ℝ) < log (2657 : ℝ) := by linarith
  have hp4 : (0 : ℝ) < log 2 := by linarith
  have h2le : (2 : ℝ) ≤ 2657 := by norm_num
  rw [liPV_eq_add h2le]
  have hU : log (2657 : ℝ) ≤ 7.89 := by linarith
  have hUN : (7.89 : ℝ) / (((40 + 1 : ℕ).succ : ℕ) : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨hp1, hp2⟩ := li_piece_S114p 40 (a := (2 : ℝ)) (b := 2657) (U := 7.89)
    (by norm_num) (by norm_num) hU hUN
  have hSb1 := liS_mono 40 (x := (7.8849529425 : ℝ)) (y := log (2657 : ℝ)) (by norm_num) hb1
  have hSb2 := liS_mono 40 (x := log (2657 : ℝ)) (y := (7.884952949 : ℝ)) hp3.le hb2
  have hSa1 := liS_mono 40 (x := (0.6931471803 : ℝ)) (y := log 2) (by norm_num) (by linarith)
  have hSa2 := liS_mono 40 (x := log 2) (y := (0.6931471806 : ℝ)) hp4.le ha2
  -- abbreviations, so that no step below has to look inside `log 2657`
  set Lb := log (log (2657 : ℝ)) with hLbdef
  set La := log (log 2) with hLadef
  set Sb := ∑ k ∈ Finset.range 40,
    (log (2657 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSbdef
  set Sa := ∑ k ∈ Finset.range 40,
    (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSadef
  set Eb := ((2657 : ℝ) - 2) * (2 * (7.89 : ℝ) ^ 40 / (((40 + 1).factorial : ℝ) * 2)) with hEbdef
  set I : ℝ := ∫ t in (2 : ℝ)..2657, 1 / log t with hIdef
  have hSbl : (396.9546439 : ℝ) ≤ Sb := le_trans S40_y_lo hSb1
  have hSbh : Sb ≤ (396.9546462 : ℝ) := le_trans hSb2 S40_y_hi
  have hSal : (0.83446103 : ℝ) ≤ Sa := le_trans S40_a_lo hSa1
  have hSah : Sa ≤ (0.83446104 : ℝ) := le_trans hSa2 S40_a_hi
  have hE : Eb ≤ 0.000000001 := piece_error_40
  have hGl : (398.5516519 : ℝ) ≤ Lb + Sb - (La + Sa) := by
    have h1 : (2.0649562 : ℝ) + 396.9546439 ≤ Lb + Sb := add_le_add hL1 hSbl
    have h2 : La + Sa ≤ (-0.3665129 : ℝ) + 0.83446104 := add_le_add hM2 hSah
    linarith
  have hGu : Lb + Sb - (La + Sa) + Eb ≤ (398.5516545 : ℝ) := by
    have h1 : Lb + Sb ≤ (2.0649563 : ℝ) + 396.9546462 := add_le_add hL2 hSbh
    have h2 : (-0.3665130 : ℝ) + 0.83446103 ≤ La + Sa := add_le_add hM1 hSal
    linarith
  have hIlow : (398.5516519 : ℝ) ≤ I := le_trans hGl hp1
  have hIhigh : I ≤ (398.5516545 : ℝ) := le_trans hp2 hGu
  have hl : (1.045 : ℝ) ≤ liPV 2 := liPV_two_ge
  have hu : liPV 2 ≤ 1.046 := LiTwo.liPV_two_le_1046
  constructor <;> linarith


/-- For `n < 52²`, trial division by `d < 52` with `d² ≤ n` decides primality. -/
lemma trial_iff {n : ℕ} (hn : n < 2704) :
    (decide (2 ≤ n) && (List.range 52).all (fun d => d < 2 || n < d * d || n % d != 0)) = true
      ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have hm52 : m < 52 := by
      by_contra hc
      have : 52 * 52 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    have := h m hm52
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

/-- The number of primes below `N ≤ 2704`, through the trial division test. -/
lemma card_primes_eq {N : ℕ} (hN : N ≤ 2704) [DecidablePred Nat.Prime] :
    ((Finset.range N).filter (fun n => n.Prime)).card =
      ((Finset.range N).filter (fun n => (decide (2 ≤ n) && (List.range 52).all
        (fun d => d < 2 || n < d * d || n % d != 0)) = true)).card := by
  rw [Finset.filter_congr (fun n hn => (trial_iff (by simp at hn; omega)).symm)]

/-- `π 2657 = π 2658 = 384`: the count of primes in `range 2658` and `range 2659`. PROVED
by a kernel computation. -/
lemma card_primes_2658 [DecidablePred Nat.Prime] :
    ((Finset.range 2658).filter (fun n => n.Prime)).card = 384 ∧
      ((Finset.range 2659).filter (fun n => n.Prime)).card = 384 := by
  rw [card_primes_eq (by norm_num), card_primes_eq (by norm_num)]
  constructor <;> decide +kernel

/-- `π x = 384` for `2657 ≤ x < 2659`. -/
theorem primeCount_eq_384 (x : ℝ) (h1 : 2657 ≤ x) (h2 : x < 2659) : primeCount x = 384 := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hf1 : 2657 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hf2 : ⌊x⌋₊ < 2659 := (Nat.floor_lt hx0).mpr (by exact_mod_cast h2)
  unfold primeCount
  obtain ⟨c1, c2⟩ := card_primes_2658
  rcases (show ⌊x⌋₊ = 2657 ∨ ⌊x⌋₊ = 2658 by omega) with h | h
  · rw [h]; exact_mod_cast c1
  · rw [h]; exact_mod_cast c2

lemma exp_eight_lt : exp 8 < 2981 := by
  have h : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  have h1 := exp_one_lt_d9
  have h0 := exp_pos 1
  calc exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := by gcongr
    _ < 2981 := by norm_num

/-- `7.87 ≤ log x` for `x ≥ 2657`, from `e⁸ < 2981` and `e^{0.13} ≥ 1.13`. -/
lemma log_ge_787 {x : ℝ} (hx : 2657 ≤ x) : 7.87 ≤ log x := by
  rw [le_log_iff_exp_le (by linarith)]
  have h : exp 7.87 * exp 0.13 = exp 8 := by rw [← exp_add]; norm_num
  have h2 := add_one_le_exp (0.13 : ℝ)
  have h3 := exp_eight_lt
  have h4 := exp_pos 7.87
  nlinarith

/-- `li x - li 2657 ≤ (x - 2657) / 7.87` for `2657 ≤ x`, from `1 / log t ≤ 1 / 7.87`. -/
lemma liPV_incr (x : ℝ) (hx : 2657 ≤ x) : liPV x ≤ liPV 2657 + (x - 2657) / 7.87 := by
  have hii : ∀ u v : ℝ, 2 ≤ u → 2 ≤ v →
      IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume u v := by
    intro u v hu hv
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        rw [Set.mem_uIcc] at ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
    · intro t ht
      rw [Set.mem_uIcc] at ht
      have : (1 : ℝ) < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      exact (Real.log_pos this).ne'
  rw [liPV_eq_add (by linarith), liPV_eq_add (by norm_num : (2 : ℝ) ≤ 2657),
    ← intervalIntegral.integral_add_adjacent_intervals (hii 2 2657 (by norm_num) (by norm_num))
      (hii 2657 x (by norm_num) (by linarith))]
  have hI : (∫ t in (2657 : ℝ)..x, 1 / log t) ≤ ∫ t in (2657 : ℝ)..x, (1 / 7.87 : ℝ) := by
    apply intervalIntegral.integral_mono_on hx (hii 2657 x (by norm_num) (by linarith))
      intervalIntegrable_const
    intro t ht
    have hl := log_ge_787 ht.1
    exact one_div_le_one_div_of_le (by norm_num) hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have : (x - 2657) * (1 / 7.87 : ℝ) = (x - 2657) / 7.87 := by ring
  linarith

/-- Schoenfeld 1976 p. 340: (6.18) holds for `2657 ≤ x < 2659`. PROVED from the LEAF
`liPV_2657_encl`. -/
theorem direct_2657_of_leaf : ∀ x : ℝ, 2657 ≤ x → x < 2659 →
    |primeCount x - liPV x| < √x * log x / (8 * π) := by
  intro x h1 h2
  obtain ⟨lo, hi⟩ := liPV_2657_encl
  have hpc := primeCount_eq_384 x h1 h2
  have hmono := BrentRangeS63.liPV_mono 2657 x (by norm_num) h1
  have hinc := liPV_incr x h1
  have hl := log_ge_787 h1
  have hs : 51.5 ≤ √x := by
    rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have hpi : π < 3.1416 := pi_lt_d4
  have hpi0 : 0 < π := pi_pos
  rw [hpc, abs_sub_comm, abs_of_pos (by linarith), lt_div_iff₀ (by positivity)]
  have hprod : 51.5 * 7.87 ≤ √x * log x := by nlinarith
  have hd : liPV x - 384 ≤ 15.87 := by
    have : (x - 2657) / 7.87 ≤ 2 / 7.87 := by gcongr; linarith
    have : (2 : ℝ) / 7.87 ≤ 0.26 := by norm_num
    linarith
  have hd0 : 0 ≤ liPV x - 384 := by linarith
  nlinarith

/-- For `n < 57²`, trial division by `d < 57` with `d² ≤ n` decides primality. -/
lemma trial_iff57 {n : ℕ} (hn : n < 3249) :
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

/-- The number of primes below `N ≤ 3249`, through the trial division test. -/
lemma card_primes_eq57 {N : ℕ} (hN : N ≤ 3249) [DecidablePred Nat.Prime] :
    ((Finset.range N).filter (fun n => n.Prime)).card =
      ((Finset.range N).filter (fun n => (decide (2 ≤ n) && (List.range 57).all
        (fun d => d < 2 || n < d * d || n % d != 0)) = true)).card := by
  rw [Finset.filter_congr (fun n hn => (trial_iff57 (by simp at hn; omega)).symm)]

/-- The eight block counts `π (B - 1)` for `B = 2723, 2787, ..., 3169`. PROVED by kernel
computation. -/
lemma block_counts [DecidablePred Nat.Prime] :
    ((Finset.range 2723).filter (fun n => n.Prime)).card = 397 ∧
    ((Finset.range 2787).filter (fun n => n.Prime)).card = 404 ∧
    ((Finset.range 2851).filter (fun n => n.Prime)).card = 413 ∧
    ((Finset.range 2915).filter (fun n => n.Prime)).card = 421 ∧
    ((Finset.range 2979).filter (fun n => n.Prime)).card = 429 ∧
    ((Finset.range 3043).filter (fun n => n.Prime)).card = 436 ∧
    ((Finset.range 3107).filter (fun n => n.Prime)).card = 442 ∧
    ((Finset.range 3169).filter (fun n => n.Prime)).card = 448 := by
  simp only [card_primes_eq57 (by norm_num : (2723 : ℕ) ≤ 3249),
    card_primes_eq57 (by norm_num : (2787 : ℕ) ≤ 3249),
    card_primes_eq57 (by norm_num : (2851 : ℕ) ≤ 3249),
    card_primes_eq57 (by norm_num : (2915 : ℕ) ≤ 3249),
    card_primes_eq57 (by norm_num : (2979 : ℕ) ≤ 3249),
    card_primes_eq57 (by norm_num : (3043 : ℕ) ≤ 3249),
    card_primes_eq57 (by norm_num : (3107 : ℕ) ≤ 3249),
    card_primes_eq57 (by norm_num : (3169 : ℕ) ≤ 3249)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `π n ≤ #{p < B prime}` for `n < B`. -/
lemma primeCount_le_block (n B : ℕ) (h : n < B) :
    primeCount (n : ℝ) ≤ (((Finset.range B).filter (fun p => p.Prime)).card : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_subset_range.mpr (by omega)))

/-- `log t ≤ 8.07` for `0 < t ≤ 3169`, from `e⁸ > 2980` and `e^{0.07} ≥ 1.07`. -/
lemma log_le_807 {t : ℝ} (h0 : 0 < t) (ht : t ≤ 3169) : log t ≤ 8.07 := by
  rw [log_le_iff_le_exp h0]
  have h : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
  have h8 : 2980 < exp 8 := by
    rw [h]
    have h1 := exp_one_gt_d9
    calc (2980 : ℝ) < (2.7182818283 : ℝ) ^ 8 := by norm_num
      _ < exp 1 ^ 8 := by gcongr
  have he : exp 8 * exp 0.07 = exp 8.07 := by rw [← exp_add]; norm_num
  have h2 := add_one_le_exp (0.07 : ℝ)
  nlinarith

/-- `li x ≥ li 2657 + (x - 2657) / 8.07` for `2657 ≤ x ≤ 3169`. -/
lemma liPV_lower (x : ℝ) (hx : 2657 ≤ x) (hx2 : x ≤ 3169) :
    liPV 2657 + (x - 2657) / 8.07 ≤ liPV x := by
  rw [liPV_eq_add (show (2 : ℝ) ≤ x by linarith), liPV_eq_add (by norm_num : (2 : ℝ) ≤ 2657),
    split (a := 2) (b := 2657) (c := x) (by norm_num) (by norm_num) (by linarith)]
  have hI : ∫ t in (2657 : ℝ)..x, (1 / 8.07 : ℝ) ≤ (∫ t in (2657 : ℝ)..x, 1 / log t) := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
      (ii_inv_log (by norm_num) (by linarith))
    intro t ht
    have hl := log_le_807 (t := t) (by linarith [ht.1]) (by linarith [ht.2])
    exact one_div_le_one_div_of_le (log_pos (by linarith [ht.1])) hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have : (x - 2657) * (1 / 8.07 : ℝ) = (x - 2657) / 8.07 := by ring
  linarith

/-- Schoenfeld 1976 p. 340, first column of the table: `li n - π n > 0` for
`2659 ≤ n < 3169`. PROVED from `liPV_2657_encl_S76` and the block counts. -/
theorem first_column : ∀ n : ℕ, 2659 ≤ n → n < 3169 → 0 < liPV n - primeCount n := by
  intro n h1 h2
  classical
  have hli := (liPV_2657_encl).1
  have hnR1 : (2659 : ℝ) ≤ n := by exact_mod_cast h1
  have hnR2 : (n : ℝ) < 3169 := by exact_mod_cast h2
  have hlow := liPV_lower n (by linarith) hnR2.le
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := block_counts
  have key : ∀ A B : ℕ, A ≤ n → n < B → B ≤ 3169 →
      ((((Finset.range B).filter (fun p => p.Prime)).card : ℕ) : ℝ) <
        399.59 + ((A : ℝ) - 2657) / 8.07 → 0 < liPV n - primeCount n := by
    intro A B hA hB _ hc
    have hp := primeCount_le_block n B hB
    have hAR : (A : ℝ) ≤ n := by exact_mod_cast hA
    have : ((A : ℝ) - 2657) / 8.07 ≤ ((n : ℝ) - 2657) / 8.07 := by gcongr
    linarith
  rcases (show n < 2723 ∨ (2723 ≤ n ∧ n < 2787) ∨ (2787 ≤ n ∧ n < 2851) ∨
      (2851 ≤ n ∧ n < 2915) ∨ (2915 ≤ n ∧ n < 2979) ∨ (2979 ≤ n ∧ n < 3043) ∨
      (3043 ≤ n ∧ n < 3107) ∨ 3107 ≤ n by omega) with
    h | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ha
  · exact key 2659 2723 h1 h (by norm_num) (by rw [c1]; norm_num)
  · exact key 2723 2787 ha h (by norm_num) (by rw [c2]; norm_num)
  · exact key 2787 2851 ha h (by norm_num) (by rw [c3]; norm_num)
  · exact key 2851 2915 ha h (by norm_num) (by rw [c4]; norm_num)
  · exact key 2915 2979 ha h (by norm_num) (by rw [c5]; norm_num)
  · exact key 2979 3043 ha h (by norm_num) (by rw [c6]; norm_num)
  · exact key 3043 3107 ha h (by norm_num) (by rw [c7]; norm_num)
  · exact key 3107 3169 ha h2 (by norm_num) (by rw [c8]; norm_num)

/-- `primeCount` is monotone. -/
private lemma pc_mono {x y : ℝ} (h : x ≤ y) : primeCount x ≤ primeCount y := by
  unfold primeCount
  have h1 : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono h
  have h2 : ((Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime)).card ≤
      ((Finset.range (⌊y⌋₊ + 1)).filter (fun p => p.Prime)).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  exact_mod_cast h2

/-- `primeCount` is constant on a prime-free run `[p, q)`. -/
private lemma pc_const {p q k : ℕ} (hp : primeCount (p : ℝ) = (k : ℝ))
    (hq : primeCount ((q - 1 : ℕ) : ℝ) = (k : ℝ))
    {n : ℕ} (h1 : p ≤ n) (h2 : n < q) : primeCount (n : ℝ) = (k : ℝ) := by
  have h3 : (n : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
    have : n ≤ q - 1 := by omega
    exact_mod_cast this
  have ha : primeCount (p : ℝ) ≤ primeCount (n : ℝ) := pc_mono (by exact_mod_cast h1)
  have hb : primeCount (n : ℝ) ≤ primeCount ((q - 1 : ℕ) : ℝ) := pc_mono h3
  linarith

/-- `log x / √x ≤ F` on `[a, ∞)`, from the value at `a`. -/
private lemma F_block {a F : ℝ} (ha : exp 2 ≤ a) (hF : log a / sqrt a ≤ F) :
    ∀ x : ℝ, a ≤ x → log x / sqrt x ≤ F := by
  intro x hx
  refine le_trans ?_ hF
  exact Real.log_div_sqrt_antitoneOn ha (le_trans ha hx) hx

/-- `1 / log t` is interval integrable on `[u, v]` for `2 ≤ u, v`. -/
private lemma ii_log {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume u v := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      rw [Set.mem_uIcc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have : (1 : ℝ) < t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact (Real.log_pos this).ne'

/-- `exp 2 ≤ 2659` (the file's `exp_two_le`, which is stated later). -/
private lemma exp_two_le' : exp 2 ≤ 2659 := by
  have h : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h2 := pow_le_pow_left₀ h0.le h1.le 2
  norm_num at h2
  linarith

/-- `liPV x ≤ C + (x - a) s` on `[a, ∞)`, when `liPV a ≤ C` and `s ≥ 1 / log a`. -/
private lemma li_up_block {a C s : ℝ} (ha : 2 ≤ a) (hC : liPV a ≤ C)
    (hs : 1 / log a ≤ s) : ∀ x : ℝ, a ≤ x → liPV x ≤ C + (x - a) * s := by
  intro x hax
  have h2a : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume 2 a :=
    ii_log (le_rfl : (2 : ℝ) ≤ 2) ha
  have hax' : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume a x :=
    ii_log ha (le_trans ha hax)
  have hsplit : liPV x = liPV a + ∫ t in a..x, 1 / log t := by
    rw [liPV_eq_add ha, liPV_eq_add (le_trans ha hax),
      ← intervalIntegral.integral_add_adjacent_intervals h2a hax']
    ring
  have hpos : (0 : ℝ) < log a := Real.log_pos (by linarith)
  have hI : ∫ t in a..x, 1 / log t ≤ (x - a) * s := by
    have hmono := intervalIntegral.integral_mono_on hax hax'
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := s) :
        IntervalIntegrable (fun _ : ℝ => s) MeasureTheory.volume a x) (fun t ht => ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono
    · have ht1 : a ≤ t := ht.1
      have hlt : (1 : ℝ) < t := lt_of_lt_of_le (by linarith) ht1
      exact le_trans (one_div_le_one_div_of_le hpos (Real.log_le_log (by linarith) ht1)) hs
  rw [hsplit]
  nlinarith

private lemma li_lo_block {a b C s : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hC : C ≤ liPV a) (hs : s ≤ 1 / log b) :
    ∀ x : ℝ, a ≤ x → x ≤ b → C + (x - a) * s ≤ liPV x := by
  intro x hax hxb
  have h2a : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume 2 a :=
    ii_log (le_rfl : (2 : ℝ) ≤ 2) ha
  have hax' : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume a x :=
    ii_log ha (le_trans ha hax)
  have hsplit : liPV x = liPV a + ∫ t in a..x, 1 / log t := by
    rw [liPV_eq_add ha, liPV_eq_add (le_trans ha hax),
      ← intervalIntegral.integral_add_adjacent_intervals h2a hax']
    ring
  have hI : (x - a) * s ≤ ∫ t in a..x, 1 / log t := by
    have hmono := intervalIntegral.integral_mono_on hax
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := s) :
        IntervalIntegrable (fun _ : ℝ => s) MeasureTheory.volume a x) hax' (fun t ht => ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono
    · have ht2 : t ≤ b := le_trans ht.2 hxb
      have hlt : (1 : ℝ) < t := lt_of_lt_of_le (by linarith) ht.1
      have hpos : (0 : ℝ) < log t := Real.log_pos hlt
      exact le_trans hs (one_div_le_one_div_of_le hpos (Real.log_le_log (by linarith) ht2))
  rw [hsplit]
  nlinarith


/-! #### `primeCount` at the run ends -/

/-! #### `primeCount` at the run ends

`primeCount` is the file's own `def`, whose `Finset.filter` uses classical decidability, so
`decide` cannot evaluate it. The counts are therefore taken through the trial-division test
`trial57` (divisors below `57`, since `57² > 3169`), which is computable. -/

/-- Trial division by `d < 57` decides primality below `3249 = 57²`. -/
private lemma trial57 {n : ℕ} (hn : n < 3249) :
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

/-- `primeCount` through the trial-division count. -/
private lemma pc_trial (n : ℕ) (hn : n ≤ 3169) : primeCount (n : ℝ) =
    (((Finset.range (n + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]
  rw [Finset.filter_congr (fun p hp => (trial57 (by
    simp only [Finset.mem_range] at hp; omega)).symm)]
private lemma pcA_2659 : primeCount ((2659 : ℕ) : ℝ) = (385 : ℝ) := by
  rw [pc_trial 2659 (by norm_num)]
  have h : ((Finset.range (2659 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 385 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2662 : primeCount ((2662 : ℕ) : ℝ) = (385 : ℝ) := by
  rw [pc_trial 2662 (by norm_num)]
  have h : ((Finset.range (2662 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 385 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2663 : primeCount ((2663 : ℕ) : ℝ) = (386 : ℝ) := by
  rw [pc_trial 2663 (by norm_num)]
  have h : ((Finset.range (2663 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 386 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2670 : primeCount ((2670 : ℕ) : ℝ) = (386 : ℝ) := by
  rw [pc_trial 2670 (by norm_num)]
  have h : ((Finset.range (2670 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 386 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2671 : primeCount ((2671 : ℕ) : ℝ) = (387 : ℝ) := by
  rw [pc_trial 2671 (by norm_num)]
  have h : ((Finset.range (2671 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 387 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2676 : primeCount ((2676 : ℕ) : ℝ) = (387 : ℝ) := by
  rw [pc_trial 2676 (by norm_num)]
  have h : ((Finset.range (2676 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 387 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2677 : primeCount ((2677 : ℕ) : ℝ) = (388 : ℝ) := by
  rw [pc_trial 2677 (by norm_num)]
  have h : ((Finset.range (2677 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 388 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2678 : primeCount ((2678 : ℕ) : ℝ) = (388 : ℝ) := by
  rw [pc_trial 2678 (by norm_num)]
  have h : ((Finset.range (2678 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 388 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2679 : primeCount ((2679 : ℕ) : ℝ) = (388 : ℝ) := by
  rw [pc_trial 2679 (by norm_num)]
  have h : ((Finset.range (2679 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 388 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2682 : primeCount ((2682 : ℕ) : ℝ) = (388 : ℝ) := by
  rw [pc_trial 2682 (by norm_num)]
  have h : ((Finset.range (2682 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 388 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2683 : primeCount ((2683 : ℕ) : ℝ) = (389 : ℝ) := by
  rw [pc_trial 2683 (by norm_num)]
  have h : ((Finset.range (2683 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 389 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2686 : primeCount ((2686 : ℕ) : ℝ) = (389 : ℝ) := by
  rw [pc_trial 2686 (by norm_num)]
  have h : ((Finset.range (2686 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 389 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2687 : primeCount ((2687 : ℕ) : ℝ) = (390 : ℝ) := by
  rw [pc_trial 2687 (by norm_num)]
  have h : ((Finset.range (2687 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 390 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2688 : primeCount ((2688 : ℕ) : ℝ) = (390 : ℝ) := by
  rw [pc_trial 2688 (by norm_num)]
  have h : ((Finset.range (2688 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 390 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2689 : primeCount ((2689 : ℕ) : ℝ) = (391 : ℝ) := by
  rw [pc_trial 2689 (by norm_num)]
  have h : ((Finset.range (2689 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 391 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2692 : primeCount ((2692 : ℕ) : ℝ) = (391 : ℝ) := by
  rw [pc_trial 2692 (by norm_num)]
  have h : ((Finset.range (2692 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 391 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2693 : primeCount ((2693 : ℕ) : ℝ) = (392 : ℝ) := by
  rw [pc_trial 2693 (by norm_num)]
  have h : ((Finset.range (2693 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 392 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2698 : primeCount ((2698 : ℕ) : ℝ) = (392 : ℝ) := by
  rw [pc_trial 2698 (by norm_num)]
  have h : ((Finset.range (2698 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 392 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2699 : primeCount ((2699 : ℕ) : ℝ) = (393 : ℝ) := by
  rw [pc_trial 2699 (by norm_num)]
  have h : ((Finset.range (2699 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 393 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2706 : primeCount ((2706 : ℕ) : ℝ) = (393 : ℝ) := by
  rw [pc_trial 2706 (by norm_num)]
  have h : ((Finset.range (2706 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 393 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2707 : primeCount ((2707 : ℕ) : ℝ) = (394 : ℝ) := by
  rw [pc_trial 2707 (by norm_num)]
  have h : ((Finset.range (2707 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 394 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2710 : primeCount ((2710 : ℕ) : ℝ) = (394 : ℝ) := by
  rw [pc_trial 2710 (by norm_num)]
  have h : ((Finset.range (2710 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 394 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2711 : primeCount ((2711 : ℕ) : ℝ) = (395 : ℝ) := by
  rw [pc_trial 2711 (by norm_num)]
  have h : ((Finset.range (2711 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 395 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2712 : primeCount ((2712 : ℕ) : ℝ) = (395 : ℝ) := by
  rw [pc_trial 2712 (by norm_num)]
  have h : ((Finset.range (2712 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 395 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2713 : primeCount ((2713 : ℕ) : ℝ) = (396 : ℝ) := by
  rw [pc_trial 2713 (by norm_num)]
  have h : ((Finset.range (2713 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 396 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2718 : primeCount ((2718 : ℕ) : ℝ) = (396 : ℝ) := by
  rw [pc_trial 2718 (by norm_num)]
  have h : ((Finset.range (2718 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 396 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2719 : primeCount ((2719 : ℕ) : ℝ) = (397 : ℝ) := by
  rw [pc_trial 2719 (by norm_num)]
  have h : ((Finset.range (2719 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 397 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2728 : primeCount ((2728 : ℕ) : ℝ) = (397 : ℝ) := by
  rw [pc_trial 2728 (by norm_num)]
  have h : ((Finset.range (2728 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 397 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2729 : primeCount ((2729 : ℕ) : ℝ) = (398 : ℝ) := by
  rw [pc_trial 2729 (by norm_num)]
  have h : ((Finset.range (2729 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 398 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2730 : primeCount ((2730 : ℕ) : ℝ) = (398 : ℝ) := by
  rw [pc_trial 2730 (by norm_num)]
  have h : ((Finset.range (2730 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 398 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2731 : primeCount ((2731 : ℕ) : ℝ) = (399 : ℝ) := by
  rw [pc_trial 2731 (by norm_num)]
  have h : ((Finset.range (2731 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 399 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2738 : primeCount ((2738 : ℕ) : ℝ) = (399 : ℝ) := by
  rw [pc_trial 2738 (by norm_num)]
  have h : ((Finset.range (2738 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 399 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2739 : primeCount ((2739 : ℕ) : ℝ) = (399 : ℝ) := by
  rw [pc_trial 2739 (by norm_num)]
  have h : ((Finset.range (2739 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 399 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2740 : primeCount ((2740 : ℕ) : ℝ) = (399 : ℝ) := by
  rw [pc_trial 2740 (by norm_num)]
  have h : ((Finset.range (2740 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 399 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2741 : primeCount ((2741 : ℕ) : ℝ) = (400 : ℝ) := by
  rw [pc_trial 2741 (by norm_num)]
  have h : ((Finset.range (2741 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 400 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2748 : primeCount ((2748 : ℕ) : ℝ) = (400 : ℝ) := by
  rw [pc_trial 2748 (by norm_num)]
  have h : ((Finset.range (2748 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 400 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2749 : primeCount ((2749 : ℕ) : ℝ) = (401 : ℝ) := by
  rw [pc_trial 2749 (by norm_num)]
  have h : ((Finset.range (2749 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 401 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2752 : primeCount ((2752 : ℕ) : ℝ) = (401 : ℝ) := by
  rw [pc_trial 2752 (by norm_num)]
  have h : ((Finset.range (2752 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 401 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2753 : primeCount ((2753 : ℕ) : ℝ) = (402 : ℝ) := by
  rw [pc_trial 2753 (by norm_num)]
  have h : ((Finset.range (2753 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 402 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2758 : primeCount ((2758 : ℕ) : ℝ) = (402 : ℝ) := by
  rw [pc_trial 2758 (by norm_num)]
  have h : ((Finset.range (2758 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 402 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2759 : primeCount ((2759 : ℕ) : ℝ) = (402 : ℝ) := by
  rw [pc_trial 2759 (by norm_num)]
  have h : ((Finset.range (2759 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 402 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2766 : primeCount ((2766 : ℕ) : ℝ) = (402 : ℝ) := by
  rw [pc_trial 2766 (by norm_num)]
  have h : ((Finset.range (2766 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 402 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2767 : primeCount ((2767 : ℕ) : ℝ) = (403 : ℝ) := by
  rw [pc_trial 2767 (by norm_num)]
  have h : ((Finset.range (2767 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 403 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2776 : primeCount ((2776 : ℕ) : ℝ) = (403 : ℝ) := by
  rw [pc_trial 2776 (by norm_num)]
  have h : ((Finset.range (2776 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 403 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2777 : primeCount ((2777 : ℕ) : ℝ) = (404 : ℝ) := by
  rw [pc_trial 2777 (by norm_num)]
  have h : ((Finset.range (2777 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 404 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2778 : primeCount ((2778 : ℕ) : ℝ) = (404 : ℝ) := by
  rw [pc_trial 2778 (by norm_num)]
  have h : ((Finset.range (2778 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 404 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2779 : primeCount ((2779 : ℕ) : ℝ) = (404 : ℝ) := by
  rw [pc_trial 2779 (by norm_num)]
  have h : ((Finset.range (2779 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 404 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2788 : primeCount ((2788 : ℕ) : ℝ) = (404 : ℝ) := by
  rw [pc_trial 2788 (by norm_num)]
  have h : ((Finset.range (2788 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 404 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2789 : primeCount ((2789 : ℕ) : ℝ) = (405 : ℝ) := by
  rw [pc_trial 2789 (by norm_num)]
  have h : ((Finset.range (2789 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 405 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2790 : primeCount ((2790 : ℕ) : ℝ) = (405 : ℝ) := by
  rw [pc_trial 2790 (by norm_num)]
  have h : ((Finset.range (2790 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 405 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2791 : primeCount ((2791 : ℕ) : ℝ) = (406 : ℝ) := by
  rw [pc_trial 2791 (by norm_num)]
  have h : ((Finset.range (2791 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 406 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2796 : primeCount ((2796 : ℕ) : ℝ) = (406 : ℝ) := by
  rw [pc_trial 2796 (by norm_num)]
  have h : ((Finset.range (2796 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 406 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2797 : primeCount ((2797 : ℕ) : ℝ) = (407 : ℝ) := by
  rw [pc_trial 2797 (by norm_num)]
  have h : ((Finset.range (2797 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 407 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2798 : primeCount ((2798 : ℕ) : ℝ) = (407 : ℝ) := by
  rw [pc_trial 2798 (by norm_num)]
  have h : ((Finset.range (2798 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 407 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2799 : primeCount ((2799 : ℕ) : ℝ) = (407 : ℝ) := by
  rw [pc_trial 2799 (by norm_num)]
  have h : ((Finset.range (2799 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 407 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2800 : primeCount ((2800 : ℕ) : ℝ) = (407 : ℝ) := by
  rw [pc_trial 2800 (by norm_num)]
  have h : ((Finset.range (2800 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 407 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2801 : primeCount ((2801 : ℕ) : ℝ) = (408 : ℝ) := by
  rw [pc_trial 2801 (by norm_num)]
  have h : ((Finset.range (2801 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 408 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2802 : primeCount ((2802 : ℕ) : ℝ) = (408 : ℝ) := by
  rw [pc_trial 2802 (by norm_num)]
  have h : ((Finset.range (2802 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 408 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2803 : primeCount ((2803 : ℕ) : ℝ) = (409 : ℝ) := by
  rw [pc_trial 2803 (by norm_num)]
  have h : ((Finset.range (2803 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 409 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2818 : primeCount ((2818 : ℕ) : ℝ) = (409 : ℝ) := by
  rw [pc_trial 2818 (by norm_num)]
  have h : ((Finset.range (2818 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 409 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2819 : primeCount ((2819 : ℕ) : ℝ) = (410 : ℝ) := by
  rw [pc_trial 2819 (by norm_num)]
  have h : ((Finset.range (2819 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 410 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2832 : primeCount ((2832 : ℕ) : ℝ) = (410 : ℝ) := by
  rw [pc_trial 2832 (by norm_num)]
  have h : ((Finset.range (2832 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 410 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2833 : primeCount ((2833 : ℕ) : ℝ) = (411 : ℝ) := by
  rw [pc_trial 2833 (by norm_num)]
  have h : ((Finset.range (2833 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 411 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2836 : primeCount ((2836 : ℕ) : ℝ) = (411 : ℝ) := by
  rw [pc_trial 2836 (by norm_num)]
  have h : ((Finset.range (2836 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 411 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2837 : primeCount ((2837 : ℕ) : ℝ) = (412 : ℝ) := by
  rw [pc_trial 2837 (by norm_num)]
  have h : ((Finset.range (2837 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 412 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2838 : primeCount ((2838 : ℕ) : ℝ) = (412 : ℝ) := by
  rw [pc_trial 2838 (by norm_num)]
  have h : ((Finset.range (2838 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 412 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2839 : primeCount ((2839 : ℕ) : ℝ) = (412 : ℝ) := by
  rw [pc_trial 2839 (by norm_num)]
  have h : ((Finset.range (2839 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 412 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2842 : primeCount ((2842 : ℕ) : ℝ) = (412 : ℝ) := by
  rw [pc_trial 2842 (by norm_num)]
  have h : ((Finset.range (2842 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 412 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2843 : primeCount ((2843 : ℕ) : ℝ) = (413 : ℝ) := by
  rw [pc_trial 2843 (by norm_num)]
  have h : ((Finset.range (2843 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 413 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2850 : primeCount ((2850 : ℕ) : ℝ) = (413 : ℝ) := by
  rw [pc_trial 2850 (by norm_num)]
  have h : ((Finset.range (2850 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 413 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2851 : primeCount ((2851 : ℕ) : ℝ) = (414 : ℝ) := by
  rw [pc_trial 2851 (by norm_num)]
  have h : ((Finset.range (2851 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 414 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2856 : primeCount ((2856 : ℕ) : ℝ) = (414 : ℝ) := by
  rw [pc_trial 2856 (by norm_num)]
  have h : ((Finset.range (2856 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 414 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2857 : primeCount ((2857 : ℕ) : ℝ) = (415 : ℝ) := by
  rw [pc_trial 2857 (by norm_num)]
  have h : ((Finset.range (2857 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 415 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2858 : primeCount ((2858 : ℕ) : ℝ) = (415 : ℝ) := by
  rw [pc_trial 2858 (by norm_num)]
  have h : ((Finset.range (2858 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 415 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2859 : primeCount ((2859 : ℕ) : ℝ) = (415 : ℝ) := by
  rw [pc_trial 2859 (by norm_num)]
  have h : ((Finset.range (2859 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 415 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2860 : primeCount ((2860 : ℕ) : ℝ) = (415 : ℝ) := by
  rw [pc_trial 2860 (by norm_num)]
  have h : ((Finset.range (2860 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 415 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2861 : primeCount ((2861 : ℕ) : ℝ) = (416 : ℝ) := by
  rw [pc_trial 2861 (by norm_num)]
  have h : ((Finset.range (2861 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 416 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2878 : primeCount ((2878 : ℕ) : ℝ) = (416 : ℝ) := by
  rw [pc_trial 2878 (by norm_num)]
  have h : ((Finset.range (2878 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 416 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2879 : primeCount ((2879 : ℕ) : ℝ) = (417 : ℝ) := by
  rw [pc_trial 2879 (by norm_num)]
  have h : ((Finset.range (2879 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 417 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2886 : primeCount ((2886 : ℕ) : ℝ) = (417 : ℝ) := by
  rw [pc_trial 2886 (by norm_num)]
  have h : ((Finset.range (2886 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 417 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2887 : primeCount ((2887 : ℕ) : ℝ) = (418 : ℝ) := by
  rw [pc_trial 2887 (by norm_num)]
  have h : ((Finset.range (2887 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 418 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2896 : primeCount ((2896 : ℕ) : ℝ) = (418 : ℝ) := by
  rw [pc_trial 2896 (by norm_num)]
  have h : ((Finset.range (2896 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 418 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2897 : primeCount ((2897 : ℕ) : ℝ) = (419 : ℝ) := by
  rw [pc_trial 2897 (by norm_num)]
  have h : ((Finset.range (2897 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 419 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2898 : primeCount ((2898 : ℕ) : ℝ) = (419 : ℝ) := by
  rw [pc_trial 2898 (by norm_num)]
  have h : ((Finset.range (2898 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 419 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2899 : primeCount ((2899 : ℕ) : ℝ) = (419 : ℝ) := by
  rw [pc_trial 2899 (by norm_num)]
  have h : ((Finset.range (2899 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 419 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2902 : primeCount ((2902 : ℕ) : ℝ) = (419 : ℝ) := by
  rw [pc_trial 2902 (by norm_num)]
  have h : ((Finset.range (2902 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 419 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2903 : primeCount ((2903 : ℕ) : ℝ) = (420 : ℝ) := by
  rw [pc_trial 2903 (by norm_num)]
  have h : ((Finset.range (2903 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 420 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2908 : primeCount ((2908 : ℕ) : ℝ) = (420 : ℝ) := by
  rw [pc_trial 2908 (by norm_num)]
  have h : ((Finset.range (2908 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 420 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2909 : primeCount ((2909 : ℕ) : ℝ) = (421 : ℝ) := by
  rw [pc_trial 2909 (by norm_num)]
  have h : ((Finset.range (2909 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 421 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2916 : primeCount ((2916 : ℕ) : ℝ) = (421 : ℝ) := by
  rw [pc_trial 2916 (by norm_num)]
  have h : ((Finset.range (2916 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 421 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2917 : primeCount ((2917 : ℕ) : ℝ) = (422 : ℝ) := by
  rw [pc_trial 2917 (by norm_num)]
  have h : ((Finset.range (2917 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 422 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2918 : primeCount ((2918 : ℕ) : ℝ) = (422 : ℝ) := by
  rw [pc_trial 2918 (by norm_num)]
  have h : ((Finset.range (2918 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 422 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2919 : primeCount ((2919 : ℕ) : ℝ) = (422 : ℝ) := by
  rw [pc_trial 2919 (by norm_num)]
  have h : ((Finset.range (2919 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 422 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2926 : primeCount ((2926 : ℕ) : ℝ) = (422 : ℝ) := by
  rw [pc_trial 2926 (by norm_num)]
  have h : ((Finset.range (2926 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 422 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2927 : primeCount ((2927 : ℕ) : ℝ) = (423 : ℝ) := by
  rw [pc_trial 2927 (by norm_num)]
  have h : ((Finset.range (2927 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 423 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2938 : primeCount ((2938 : ℕ) : ℝ) = (423 : ℝ) := by
  rw [pc_trial 2938 (by norm_num)]
  have h : ((Finset.range (2938 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 423 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2939 : primeCount ((2939 : ℕ) : ℝ) = (424 : ℝ) := by
  rw [pc_trial 2939 (by norm_num)]
  have h : ((Finset.range (2939 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 424 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2952 : primeCount ((2952 : ℕ) : ℝ) = (424 : ℝ) := by
  rw [pc_trial 2952 (by norm_num)]
  have h : ((Finset.range (2952 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 424 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2953 : primeCount ((2953 : ℕ) : ℝ) = (425 : ℝ) := by
  rw [pc_trial 2953 (by norm_num)]
  have h : ((Finset.range (2953 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 425 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2956 : primeCount ((2956 : ℕ) : ℝ) = (425 : ℝ) := by
  rw [pc_trial 2956 (by norm_num)]
  have h : ((Finset.range (2956 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 425 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2957 : primeCount ((2957 : ℕ) : ℝ) = (426 : ℝ) := by
  rw [pc_trial 2957 (by norm_num)]
  have h : ((Finset.range (2957 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 426 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2958 : primeCount ((2958 : ℕ) : ℝ) = (426 : ℝ) := by
  rw [pc_trial 2958 (by norm_num)]
  have h : ((Finset.range (2958 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 426 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2959 : primeCount ((2959 : ℕ) : ℝ) = (426 : ℝ) := by
  rw [pc_trial 2959 (by norm_num)]
  have h : ((Finset.range (2959 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 426 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2962 : primeCount ((2962 : ℕ) : ℝ) = (426 : ℝ) := by
  rw [pc_trial 2962 (by norm_num)]
  have h : ((Finset.range (2962 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 426 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2963 : primeCount ((2963 : ℕ) : ℝ) = (427 : ℝ) := by
  rw [pc_trial 2963 (by norm_num)]
  have h : ((Finset.range (2963 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 427 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2968 : primeCount ((2968 : ℕ) : ℝ) = (427 : ℝ) := by
  rw [pc_trial 2968 (by norm_num)]
  have h : ((Finset.range (2968 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 427 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2969 : primeCount ((2969 : ℕ) : ℝ) = (428 : ℝ) := by
  rw [pc_trial 2969 (by norm_num)]
  have h : ((Finset.range (2969 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 428 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2970 : primeCount ((2970 : ℕ) : ℝ) = (428 : ℝ) := by
  rw [pc_trial 2970 (by norm_num)]
  have h : ((Finset.range (2970 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 428 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2971 : primeCount ((2971 : ℕ) : ℝ) = (429 : ℝ) := by
  rw [pc_trial 2971 (by norm_num)]
  have h : ((Finset.range (2971 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 429 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2978 : primeCount ((2978 : ℕ) : ℝ) = (429 : ℝ) := by
  rw [pc_trial 2978 (by norm_num)]
  have h : ((Finset.range (2978 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 429 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2979 : primeCount ((2979 : ℕ) : ℝ) = (429 : ℝ) := by
  rw [pc_trial 2979 (by norm_num)]
  have h : ((Finset.range (2979 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 429 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2998 : primeCount ((2998 : ℕ) : ℝ) = (429 : ℝ) := by
  rw [pc_trial 2998 (by norm_num)]
  have h : ((Finset.range (2998 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 429 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_2999 : primeCount ((2999 : ℕ) : ℝ) = (430 : ℝ) := by
  rw [pc_trial 2999 (by norm_num)]
  have h : ((Finset.range (2999 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 430 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3000 : primeCount ((3000 : ℕ) : ℝ) = (430 : ℝ) := by
  rw [pc_trial 3000 (by norm_num)]
  have h : ((Finset.range (3000 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 430 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3001 : primeCount ((3001 : ℕ) : ℝ) = (431 : ℝ) := by
  rw [pc_trial 3001 (by norm_num)]
  have h : ((Finset.range (3001 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 431 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3010 : primeCount ((3010 : ℕ) : ℝ) = (431 : ℝ) := by
  rw [pc_trial 3010 (by norm_num)]
  have h : ((Finset.range (3010 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 431 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3011 : primeCount ((3011 : ℕ) : ℝ) = (432 : ℝ) := by
  rw [pc_trial 3011 (by norm_num)]
  have h : ((Finset.range (3011 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 432 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3018 : primeCount ((3018 : ℕ) : ℝ) = (432 : ℝ) := by
  rw [pc_trial 3018 (by norm_num)]
  have h : ((Finset.range (3018 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 432 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3019 : primeCount ((3019 : ℕ) : ℝ) = (433 : ℝ) := by
  rw [pc_trial 3019 (by norm_num)]
  have h : ((Finset.range (3019 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 433 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3022 : primeCount ((3022 : ℕ) : ℝ) = (433 : ℝ) := by
  rw [pc_trial 3022 (by norm_num)]
  have h : ((Finset.range (3022 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 433 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3023 : primeCount ((3023 : ℕ) : ℝ) = (434 : ℝ) := by
  rw [pc_trial 3023 (by norm_num)]
  have h : ((Finset.range (3023 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 434 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3036 : primeCount ((3036 : ℕ) : ℝ) = (434 : ℝ) := by
  rw [pc_trial 3036 (by norm_num)]
  have h : ((Finset.range (3036 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 434 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3037 : primeCount ((3037 : ℕ) : ℝ) = (435 : ℝ) := by
  rw [pc_trial 3037 (by norm_num)]
  have h : ((Finset.range (3037 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 435 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3038 : primeCount ((3038 : ℕ) : ℝ) = (435 : ℝ) := by
  rw [pc_trial 3038 (by norm_num)]
  have h : ((Finset.range (3038 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 435 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3039 : primeCount ((3039 : ℕ) : ℝ) = (435 : ℝ) := by
  rw [pc_trial 3039 (by norm_num)]
  have h : ((Finset.range (3039 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 435 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3040 : primeCount ((3040 : ℕ) : ℝ) = (435 : ℝ) := by
  rw [pc_trial 3040 (by norm_num)]
  have h : ((Finset.range (3040 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 435 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3041 : primeCount ((3041 : ℕ) : ℝ) = (436 : ℝ) := by
  rw [pc_trial 3041 (by norm_num)]
  have h : ((Finset.range (3041 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 436 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3048 : primeCount ((3048 : ℕ) : ℝ) = (436 : ℝ) := by
  rw [pc_trial 3048 (by norm_num)]
  have h : ((Finset.range (3048 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 436 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3049 : primeCount ((3049 : ℕ) : ℝ) = (437 : ℝ) := by
  rw [pc_trial 3049 (by norm_num)]
  have h : ((Finset.range (3049 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 437 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3058 : primeCount ((3058 : ℕ) : ℝ) = (437 : ℝ) := by
  rw [pc_trial 3058 (by norm_num)]
  have h : ((Finset.range (3058 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 437 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3059 : primeCount ((3059 : ℕ) : ℝ) = (437 : ℝ) := by
  rw [pc_trial 3059 (by norm_num)]
  have h : ((Finset.range (3059 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 437 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3060 : primeCount ((3060 : ℕ) : ℝ) = (437 : ℝ) := by
  rw [pc_trial 3060 (by norm_num)]
  have h : ((Finset.range (3060 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 437 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3061 : primeCount ((3061 : ℕ) : ℝ) = (438 : ℝ) := by
  rw [pc_trial 3061 (by norm_num)]
  have h : ((Finset.range (3061 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 438 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3066 : primeCount ((3066 : ℕ) : ℝ) = (438 : ℝ) := by
  rw [pc_trial 3066 (by norm_num)]
  have h : ((Finset.range (3066 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 438 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3067 : primeCount ((3067 : ℕ) : ℝ) = (439 : ℝ) := by
  rw [pc_trial 3067 (by norm_num)]
  have h : ((Finset.range (3067 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 439 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3078 : primeCount ((3078 : ℕ) : ℝ) = (439 : ℝ) := by
  rw [pc_trial 3078 (by norm_num)]
  have h : ((Finset.range (3078 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 439 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3079 : primeCount ((3079 : ℕ) : ℝ) = (440 : ℝ) := by
  rw [pc_trial 3079 (by norm_num)]
  have h : ((Finset.range (3079 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 440 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3082 : primeCount ((3082 : ℕ) : ℝ) = (440 : ℝ) := by
  rw [pc_trial 3082 (by norm_num)]
  have h : ((Finset.range (3082 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 440 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3083 : primeCount ((3083 : ℕ) : ℝ) = (441 : ℝ) := by
  rw [pc_trial 3083 (by norm_num)]
  have h : ((Finset.range (3083 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 441 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3088 : primeCount ((3088 : ℕ) : ℝ) = (441 : ℝ) := by
  rw [pc_trial 3088 (by norm_num)]
  have h : ((Finset.range (3088 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 441 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3089 : primeCount ((3089 : ℕ) : ℝ) = (442 : ℝ) := by
  rw [pc_trial 3089 (by norm_num)]
  have h : ((Finset.range (3089 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 442 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3098 : primeCount ((3098 : ℕ) : ℝ) = (442 : ℝ) := by
  rw [pc_trial 3098 (by norm_num)]
  have h : ((Finset.range (3098 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 442 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3099 : primeCount ((3099 : ℕ) : ℝ) = (442 : ℝ) := by
  rw [pc_trial 3099 (by norm_num)]
  have h : ((Finset.range (3099 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 442 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3108 : primeCount ((3108 : ℕ) : ℝ) = (442 : ℝ) := by
  rw [pc_trial 3108 (by norm_num)]
  have h : ((Finset.range (3108 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 442 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3109 : primeCount ((3109 : ℕ) : ℝ) = (443 : ℝ) := by
  rw [pc_trial 3109 (by norm_num)]
  have h : ((Finset.range (3109 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 443 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3118 : primeCount ((3118 : ℕ) : ℝ) = (443 : ℝ) := by
  rw [pc_trial 3118 (by norm_num)]
  have h : ((Finset.range (3118 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 443 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3119 : primeCount ((3119 : ℕ) : ℝ) = (444 : ℝ) := by
  rw [pc_trial 3119 (by norm_num)]
  have h : ((Finset.range (3119 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 444 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3120 : primeCount ((3120 : ℕ) : ℝ) = (444 : ℝ) := by
  rw [pc_trial 3120 (by norm_num)]
  have h : ((Finset.range (3120 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 444 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3121 : primeCount ((3121 : ℕ) : ℝ) = (445 : ℝ) := by
  rw [pc_trial 3121 (by norm_num)]
  have h : ((Finset.range (3121 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 445 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3136 : primeCount ((3136 : ℕ) : ℝ) = (445 : ℝ) := by
  rw [pc_trial 3136 (by norm_num)]
  have h : ((Finset.range (3136 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 445 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3137 : primeCount ((3137 : ℕ) : ℝ) = (446 : ℝ) := by
  rw [pc_trial 3137 (by norm_num)]
  have h : ((Finset.range (3137 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 446 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3138 : primeCount ((3138 : ℕ) : ℝ) = (446 : ℝ) := by
  rw [pc_trial 3138 (by norm_num)]
  have h : ((Finset.range (3138 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 446 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3139 : primeCount ((3139 : ℕ) : ℝ) = (446 : ℝ) := by
  rw [pc_trial 3139 (by norm_num)]
  have h : ((Finset.range (3139 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 446 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3158 : primeCount ((3158 : ℕ) : ℝ) = (446 : ℝ) := by
  rw [pc_trial 3158 (by norm_num)]
  have h : ((Finset.range (3158 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 446 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3159 : primeCount ((3159 : ℕ) : ℝ) = (446 : ℝ) := by
  rw [pc_trial 3159 (by norm_num)]
  have h : ((Finset.range (3159 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 446 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3162 : primeCount ((3162 : ℕ) : ℝ) = (446 : ℝ) := by
  rw [pc_trial 3162 (by norm_num)]
  have h : ((Finset.range (3162 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 446 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3163 : primeCount ((3163 : ℕ) : ℝ) = (447 : ℝ) := by
  rw [pc_trial 3163 (by norm_num)]
  have h : ((Finset.range (3163 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 447 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3166 : primeCount ((3166 : ℕ) : ℝ) = (447 : ℝ) := by
  rw [pc_trial 3166 (by norm_num)]
  have h : ((Finset.range (3166 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 447 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3167 : primeCount ((3167 : ℕ) : ℝ) = (448 : ℝ) := by
  rw [pc_trial 3167 (by norm_num)]
  have h : ((Finset.range (3167 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 448 := by decide +kernel
  rw [h]
  norm_num
private lemma pcA_3168 : primeCount ((3168 : ℕ) : ℝ) = (448 : ℝ) := by
  rw [pc_trial 3168 (by norm_num)]
  have h : ((Finset.range (3168 + 1)).filter (fun p => (decide (2 ≤ p) && (List.range 57).all
      (fun d => d < 2 || p < d * d || p % d != 0)) = true)).card = 448 := by decide +kernel
  rw [h]
  norm_num

/-! #### Logarithms at the block starts, the square roots, and `log a / √a` -/
/-- `log 2659` enclosed, from `11 log 2 - log (1 - 611/2659)`. -/
private lemma lg_2659 : (7.8857053905 : ℝ) ≤ log (2659 : ℝ) ∧ log (2659 : ℝ) ≤ 7.8857053917 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 611 / 2659) (by norm_num) (by norm_num) 20
  have hq3 : (0.2610864050 : ℝ) ≤
      (∑ i ∈ Finset.range 20, (611 / 2659 : ℝ) ^ (i + 1) / (i + 1)) -
        (611 / 2659 : ℝ) ^ (20 + 1) / (1 - 611 / 2659) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 20, (611 / 2659 : ℝ) ^ (i + 1) / (i + 1)) +
      (611 / 2659 : ℝ) ^ (20 + 1) / (1 - 611 / 2659) ≤ 0.2610864051 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2659 : ℝ) - log 2048 = -log (1 - 611 / 2659) := by
    rw [show (1 : ℝ) - 611 / 2659 = 2048 / 2659 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2679` enclosed, from `11 log 2 - log (1 - 631/2679)`. -/
private lemma lg_2679 : (7.8931988592 : ℝ) ≤ log (2679 : ℝ) ∧ log (2679 : ℝ) ≤ 7.8931988783 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 631 / 2679) (by norm_num) (by norm_num) 12
  have hq3 : (0.2685798737 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (631 / 2679 : ℝ) ^ (i + 1) / (i + 1)) -
        (631 / 2679 : ℝ) ^ (12 + 1) / (1 - 631 / 2679) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (631 / 2679 : ℝ) ^ (i + 1) / (i + 1)) +
      (631 / 2679 : ℝ) ^ (12 + 1) / (1 - 631 / 2679) ≤ 0.2685798917 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2679 : ℝ) - log 2048 = -log (1 - 631 / 2679) := by
    rw [show (1 : ℝ) - 631 / 2679 = 2048 / 2679 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2699` enclosed, from `11 log 2 - log (1 - 651/2699)`. -/
private lemma lg_2699 : (7.9006365991 : ℝ) ≤ log (2699 : ℝ) ∧ log (2699 : ℝ) ≤ 7.9006366249 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 651 / 2699) (by norm_num) (by norm_num) 12
  have hq3 : (0.2760176136 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (651 / 2699 : ℝ) ^ (i + 1) / (i + 1)) -
        (651 / 2699 : ℝ) ^ (12 + 1) / (1 - 651 / 2699) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (651 / 2699 : ℝ) ^ (i + 1) / (i + 1)) +
      (651 / 2699 : ℝ) ^ (12 + 1) / (1 - 651 / 2699) ≤ 0.2760176383 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2699 : ℝ) - log 2048 = -log (1 - 651 / 2699) := by
    rw [show (1 : ℝ) - 651 / 2699 = 2048 / 2699 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2719` enclosed, from `11 log 2 - log (1 - 671/2719)`. -/
private lemma lg_2719 : (7.9080194259 : ℝ) ≤ log (2719 : ℝ) ∧ log (2719 : ℝ) ≤ 7.9080194606 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 671 / 2719) (by norm_num) (by norm_num) 12
  have hq3 : (0.2834004404 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (671 / 2719 : ℝ) ^ (i + 1) / (i + 1)) -
        (671 / 2719 : ℝ) ^ (12 + 1) / (1 - 671 / 2719) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (671 / 2719 : ℝ) ^ (i + 1) / (i + 1)) +
      (671 / 2719 : ℝ) ^ (12 + 1) / (1 - 671 / 2719) ≤ 0.2834004740 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2719 : ℝ) - log 2048 = -log (1 - 671 / 2719) := by
    rw [show (1 : ℝ) - 671 / 2719 = 2048 / 2719 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2739` enclosed, from `11 log 2 - log (1 - 691/2739)`. -/
private lemma lg_2739 : (7.9153481444 : ℝ) ≤ log (2739 : ℝ) ∧ log (2739 : ℝ) ≤ 7.9153481905 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 691 / 2739) (by norm_num) (by norm_num) 12
  have hq3 : (0.2907291589 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (691 / 2739 : ℝ) ^ (i + 1) / (i + 1)) -
        (691 / 2739 : ℝ) ^ (12 + 1) / (1 - 691 / 2739) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (691 / 2739 : ℝ) ^ (i + 1) / (i + 1)) +
      (691 / 2739 : ℝ) ^ (12 + 1) / (1 - 691 / 2739) ≤ 0.2907292039 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2739 : ℝ) - log 2048 = -log (1 - 691 / 2739) := by
    rw [show (1 : ℝ) - 691 / 2739 = 2048 / 2739 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2759` enclosed, from `11 log 2 - log (1 - 711/2759)`. -/
private lemma lg_2759 : (7.9226235415 : ℝ) ≤ log (2759 : ℝ) ∧ log (2759 : ℝ) ≤ 7.9226236023 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 711 / 2759) (by norm_num) (by norm_num) 12
  have hq3 : (0.2980045560 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (711 / 2759 : ℝ) ^ (i + 1) / (i + 1)) -
        (711 / 2759 : ℝ) ^ (12 + 1) / (1 - 711 / 2759) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (711 / 2759 : ℝ) ^ (i + 1) / (i + 1)) +
      (711 / 2759 : ℝ) ^ (12 + 1) / (1 - 711 / 2759) ≤ 0.2980046157 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2759 : ℝ) - log 2048 = -log (1 - 711 / 2759) := by
    rw [show (1 : ℝ) - 711 / 2759 = 2048 / 2759 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2779` enclosed, from `11 log 2 - log (1 - 731/2779)`. -/
private lemma lg_2779 : (7.9298463869 : ℝ) ≤ log (2779 : ℝ) ∧ log (2779 : ℝ) ≤ 7.9298464665 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 731 / 2779) (by norm_num) (by norm_num) 12
  have hq3 : (0.3052274014 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (731 / 2779 : ℝ) ^ (i + 1) / (i + 1)) -
        (731 / 2779 : ℝ) ^ (12 + 1) / (1 - 731 / 2779) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (731 / 2779 : ℝ) ^ (i + 1) / (i + 1)) +
      (731 / 2779 : ℝ) ^ (12 + 1) / (1 - 731 / 2779) ≤ 0.3052274799 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2779 : ℝ) - log 2048 = -log (1 - 731 / 2779) := by
    rw [show (1 : ℝ) - 731 / 2779 = 2048 / 2779 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2799` enclosed, from `11 log 2 - log (1 - 751/2799)`. -/
private lemma lg_2799 : (7.9370174339 : ℝ) ≤ log (2799 : ℝ) ∧ log (2799 : ℝ) ≤ 7.9370175372 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 751 / 2799) (by norm_num) (by norm_num) 12
  have hq3 : (0.3123984484 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (751 / 2799 : ℝ) ^ (i + 1) / (i + 1)) -
        (751 / 2799 : ℝ) ^ (12 + 1) / (1 - 751 / 2799) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (751 / 2799 : ℝ) ^ (i + 1) / (i + 1)) +
      (751 / 2799 : ℝ) ^ (12 + 1) / (1 - 751 / 2799) ≤ 0.3123985506 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2799 : ℝ) - log 2048 = -log (1 - 751 / 2799) := by
    rw [show (1 : ℝ) - 751 / 2799 = 2048 / 2799 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2819` enclosed, from `11 log 2 - log (1 - 771/2819)`. -/
private lemma lg_2819 : (7.9441374195 : ℝ) ≤ log (2819 : ℝ) ∧ log (2819 : ℝ) ≤ 7.9441375526 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 771 / 2819) (by norm_num) (by norm_num) 12
  have hq3 : (0.3195184340 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (771 / 2819 : ℝ) ^ (i + 1) / (i + 1)) -
        (771 / 2819 : ℝ) ^ (12 + 1) / (1 - 771 / 2819) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (771 / 2819 : ℝ) ^ (i + 1) / (i + 1)) +
      (771 / 2819 : ℝ) ^ (12 + 1) / (1 - 771 / 2819) ≤ 0.3195185660 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2819 : ℝ) - log 2048 = -log (1 - 771 / 2819) := by
    rw [show (1 : ℝ) - 771 / 2819 = 2048 / 2819 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2839` enclosed, from `11 log 2 - log (1 - 791/2839)`. -/
private lemma lg_2839 : (7.9512070649 : ℝ) ≤ log (2839 : ℝ) ∧ log (2839 : ℝ) ≤ 7.9512072352 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 791 / 2839) (by norm_num) (by norm_num) 12
  have hq3 : (0.3265880794 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (791 / 2839 : ℝ) ^ (i + 1) / (i + 1)) -
        (791 / 2839 : ℝ) ^ (12 + 1) / (1 - 791 / 2839) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (791 / 2839 : ℝ) ^ (i + 1) / (i + 1)) +
      (791 / 2839 : ℝ) ^ (12 + 1) / (1 - 791 / 2839) ≤ 0.3265882486 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2839 : ℝ) - log 2048 = -log (1 - 791 / 2839) := by
    rw [show (1 : ℝ) - 791 / 2839 = 2048 / 2839 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2859` enclosed, from `11 log 2 - log (1 - 811/2859)`. -/
private lemma lg_2859 : (7.9582270761 : ℝ) ≤ log (2859 : ℝ) ∧ log (2859 : ℝ) ≤ 7.9582272923 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 811 / 2859) (by norm_num) (by norm_num) 12
  have hq3 : (0.3336080906 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (811 / 2859 : ℝ) ^ (i + 1) / (i + 1)) -
        (811 / 2859 : ℝ) ^ (12 + 1) / (1 - 811 / 2859) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (811 / 2859 : ℝ) ^ (i + 1) / (i + 1)) +
      (811 / 2859 : ℝ) ^ (12 + 1) / (1 - 811 / 2859) ≤ 0.3336083057 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2859 : ℝ) - log 2048 = -log (1 - 811 / 2859) := by
    rw [show (1 : ℝ) - 811 / 2859 = 2048 / 2859 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2879` enclosed, from `11 log 2 - log (1 - 831/2879)`. -/
private lemma lg_2879 : (7.9651981441 : ℝ) ≤ log (2879 : ℝ) ∧ log (2879 : ℝ) ≤ 7.9651984167 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 831 / 2879) (by norm_num) (by norm_num) 12
  have hq3 : (0.3405791586 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (831 / 2879 : ℝ) ^ (i + 1) / (i + 1)) -
        (831 / 2879 : ℝ) ^ (12 + 1) / (1 - 831 / 2879) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (831 / 2879 : ℝ) ^ (i + 1) / (i + 1)) +
      (831 / 2879 : ℝ) ^ (12 + 1) / (1 - 831 / 2879) ≤ 0.3405794301 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2879 : ℝ) - log 2048 = -log (1 - 831 / 2879) := by
    rw [show (1 : ℝ) - 831 / 2879 = 2048 / 2879 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2899` enclosed, from `11 log 2 - log (1 - 851/2899)`. -/
private lemma lg_2899 : (7.9721209454 : ℝ) ≤ log (2899 : ℝ) ∧ log (2899 : ℝ) ≤ 7.9721212868 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 851 / 2899) (by norm_num) (by norm_num) 12
  have hq3 : (0.3475019599 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (851 / 2899 : ℝ) ^ (i + 1) / (i + 1)) -
        (851 / 2899 : ℝ) ^ (12 + 1) / (1 - 851 / 2899) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (851 / 2899 : ℝ) ^ (i + 1) / (i + 1)) +
      (851 / 2899 : ℝ) ^ (12 + 1) / (1 - 851 / 2899) ≤ 0.3475023002 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2899 : ℝ) - log 2048 = -log (1 - 851 / 2899) := by
    rw [show (1 : ℝ) - 851 / 2899 = 2048 / 2899 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2919` enclosed, from `11 log 2 - log (1 - 871/2919)`. -/
private lemma lg_2919 : (7.9789961424 : ℝ) ≤ log (2919 : ℝ) ∧ log (2919 : ℝ) ≤ 7.9789965674 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 871 / 2919) (by norm_num) (by norm_num) 12
  have hq3 : (0.3543771569 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (871 / 2919 : ℝ) ^ (i + 1) / (i + 1)) -
        (871 / 2919 : ℝ) ^ (12 + 1) / (1 - 871 / 2919) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (871 / 2919 : ℝ) ^ (i + 1) / (i + 1)) +
      (871 / 2919 : ℝ) ^ (12 + 1) / (1 - 871 / 2919) ≤ 0.3543775808 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2919 : ℝ) - log 2048 = -log (1 - 871 / 2919) := by
    rw [show (1 : ℝ) - 871 / 2919 = 2048 / 2919 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2939` enclosed, from `11 log 2 - log (1 - 891/2939)`. -/
private lemma lg_2939 : (7.9858243839 : ℝ) ≤ log (2939 : ℝ) ∧ log (2939 : ℝ) ≤ 7.9858249096 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 891 / 2939) (by norm_num) (by norm_num) 12
  have hq3 : (0.3612053984 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (891 / 2939 : ℝ) ^ (i + 1) / (i + 1)) -
        (891 / 2939 : ℝ) ^ (12 + 1) / (1 - 891 / 2939) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (891 / 2939 : ℝ) ^ (i + 1) / (i + 1)) +
      (891 / 2939 : ℝ) ^ (12 + 1) / (1 - 891 / 2939) ≤ 0.3612059230 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2939 : ℝ) - log 2048 = -log (1 - 891 / 2939) := by
    rw [show (1 : ℝ) - 891 / 2939 = 2048 / 2939 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2959` enclosed, from `11 log 2 - log (1 - 911/2959)`. -/
private lemma lg_2959 : (7.9926063050 : ℝ) ≤ log (2959 : ℝ) ∧ log (2959 : ℝ) ≤ 7.9926069514 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 911 / 2959) (by norm_num) (by norm_num) 12
  have hq3 : (0.3679873195 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (911 / 2959 : ℝ) ^ (i + 1) / (i + 1)) -
        (911 / 2959 : ℝ) ^ (12 + 1) / (1 - 911 / 2959) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (911 / 2959 : ℝ) ^ (i + 1) / (i + 1)) +
      (911 / 2959 : ℝ) ^ (12 + 1) / (1 - 911 / 2959) ≤ 0.3679879648 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2959 : ℝ) - log 2048 = -log (1 - 911 / 2959) := by
    rw [show (1 : ℝ) - 911 / 2959 = 2048 / 2959 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2979` enclosed, from `11 log 2 - log (1 - 931/2979)`. -/
private lemma lg_2979 : (7.9993425280 : ℝ) ≤ log (2979 : ℝ) ∧ log (2979 : ℝ) ≤ 7.9993433184 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 931 / 2979) (by norm_num) (by norm_num) 12
  have hq3 : (0.3747235425 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (931 / 2979 : ℝ) ^ (i + 1) / (i + 1)) -
        (931 / 2979 : ℝ) ^ (12 + 1) / (1 - 931 / 2979) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (931 / 2979 : ℝ) ^ (i + 1) / (i + 1)) +
      (931 / 2979 : ℝ) ^ (12 + 1) / (1 - 931 / 2979) ≤ 0.3747243318 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2979 : ℝ) - log 2048 = -log (1 - 931 / 2979) := by
    rw [show (1 : ℝ) - 931 / 2979 = 2048 / 2979 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 2999` enclosed, from `11 log 2 - log (1 - 951/2999)`. -/
private lemma lg_2999 : (8.0060336622 : ℝ) ≤ log (2999 : ℝ) ∧ log (2999 : ℝ) ≤ 8.0060346235 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 951 / 2999) (by norm_num) (by norm_num) 12
  have hq3 : (0.3814146767 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (951 / 2999 : ℝ) ^ (i + 1) / (i + 1)) -
        (951 / 2999 : ℝ) ^ (12 + 1) / (1 - 951 / 2999) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (951 / 2999 : ℝ) ^ (i + 1) / (i + 1)) +
      (951 / 2999 : ℝ) ^ (12 + 1) / (1 - 951 / 2999) ≤ 0.3814156369 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (2999 : ℝ) - log 2048 = -log (1 - 951 / 2999) := by
    rw [show (1 : ℝ) - 951 / 2999 = 2048 / 2999 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3019` enclosed, from `11 log 2 - log (1 - 971/3019)`. -/
private lemma lg_3019 : (8.0126803047 : ℝ) ≤ log (3019 : ℝ) ∧ log (3019 : ℝ) ≤ 8.0126814679 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 971 / 3019) (by norm_num) (by norm_num) 12
  have hq3 : (0.3880613192 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (971 / 3019 : ℝ) ^ (i + 1) / (i + 1)) -
        (971 / 3019 : ℝ) ^ (12 + 1) / (1 - 971 / 3019) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (971 / 3019 : ℝ) ^ (i + 1) / (i + 1)) +
      (971 / 3019 : ℝ) ^ (12 + 1) / (1 - 971 / 3019) ≤ 0.3880624813 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3019 : ℝ) - log 2048 = -log (1 - 971 / 3019) := by
    rw [show (1 : ℝ) - 971 / 3019 = 2048 / 3019 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3039` enclosed, from `11 log 2 - log (1 - 991/3039)`. -/
private lemma lg_3039 : (8.0192830405 : ℝ) ≤ log (3039 : ℝ) ∧ log (3039 : ℝ) ≤ 8.0192844410 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 991 / 3039) (by norm_num) (by norm_num) 12
  have hq3 : (0.3946640550 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (991 / 3039 : ℝ) ^ (i + 1) / (i + 1)) -
        (991 / 3039 : ℝ) ^ (12 + 1) / (1 - 991 / 3039) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (991 / 3039 : ℝ) ^ (i + 1) / (i + 1)) +
      (991 / 3039 : ℝ) ^ (12 + 1) / (1 - 991 / 3039) ≤ 0.3946654544 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3039 : ℝ) - log 2048 = -log (1 - 991 / 3039) := by
    rw [show (1 : ℝ) - 991 / 3039 = 2048 / 3039 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3059` enclosed, from `11 log 2 - log (1 - 1011/3059)`. -/
private lemma lg_3059 : (8.0258424426 : ℝ) ≤ log (3059 : ℝ) ∧ log (3059 : ℝ) ≤ 8.0258441207 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 1011 / 3059) (by norm_num) (by norm_num) 12
  have hq3 : (0.4012234571 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (1011 / 3059 : ℝ) ^ (i + 1) / (i + 1)) -
        (1011 / 3059 : ℝ) ^ (12 + 1) / (1 - 1011 / 3059) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (1011 / 3059 : ℝ) ^ (i + 1) / (i + 1)) +
      (1011 / 3059 : ℝ) ^ (12 + 1) / (1 - 1011 / 3059) ≤ 0.4012251341 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3059 : ℝ) - log 2048 = -log (1 - 1011 / 3059) := by
    rw [show (1 : ℝ) - 1011 / 3059 = 2048 / 3059 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3079` enclosed, from `11 log 2 - log (1 - 1031/3079)`. -/
private lemma lg_3079 : (8.0323590726 : ℝ) ≤ log (3079 : ℝ) ∧ log (3079 : ℝ) ≤ 8.0323610743 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 1031 / 3079) (by norm_num) (by norm_num) 12
  have hq3 : (0.4077400871 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (1031 / 3079 : ℝ) ^ (i + 1) / (i + 1)) -
        (1031 / 3079 : ℝ) ^ (12 + 1) / (1 - 1031 / 3079) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (1031 / 3079 : ℝ) ^ (i + 1) / (i + 1)) +
      (1031 / 3079 : ℝ) ^ (12 + 1) / (1 - 1031 / 3079) ≤ 0.4077420877 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3079 : ℝ) - log 2048 = -log (1 - 1031 / 3079) := by
    rw [show (1 : ℝ) - 1031 / 3079 = 2048 / 3079 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3099` enclosed, from `11 log 2 - log (1 - 1051/3099)`. -/
private lemma lg_3099 : (8.0388334807 : ℝ) ≤ log (3099 : ℝ) ∧ log (3099 : ℝ) ≤ 8.0388358581 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 1051 / 3099) (by norm_num) (by norm_num) 12
  have hq3 : (0.4142144952 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (1051 / 3099 : ℝ) ^ (i + 1) / (i + 1)) -
        (1051 / 3099 : ℝ) ^ (12 + 1) / (1 - 1051 / 3099) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (1051 / 3099 : ℝ) ^ (i + 1) / (i + 1)) +
      (1051 / 3099 : ℝ) ^ (12 + 1) / (1 - 1051 / 3099) ≤ 0.4142168715 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3099 : ℝ) - log 2048 = -log (1 - 1051 / 3099) := by
    rw [show (1 : ℝ) - 1051 / 3099 = 2048 / 3099 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3119` enclosed, from `11 log 2 - log (1 - 1071/3119)`. -/
private lemma lg_3119 : (8.0452662064 : ℝ) ≤ log (3119 : ℝ) ∧ log (3119 : ℝ) ≤ 8.0452690180 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 1071 / 3119) (by norm_num) (by norm_num) 12
  have hq3 : (0.4206472209 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (1071 / 3119 : ℝ) ^ (i + 1) / (i + 1)) -
        (1071 / 3119 : ℝ) ^ (12 + 1) / (1 - 1071 / 3119) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (1071 / 3119 : ℝ) ^ (i + 1) / (i + 1)) +
      (1071 / 3119 : ℝ) ^ (12 + 1) / (1 - 1071 / 3119) ≤ 0.4206500314 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3119 : ℝ) - log 2048 = -log (1 - 1071 / 3119) := by
    rw [show (1 : ℝ) - 1071 / 3119 = 2048 / 3119 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3139` enclosed, from `11 log 2 - log (1 - 1091/3139)`. -/
private lemma lg_3139 : (8.0516577780 : ℝ) ≤ log (3139 : ℝ) ∧ log (3139 : ℝ) ≤ 8.0516610899 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 1091 / 3139) (by norm_num) (by norm_num) 12
  have hq3 : (0.4270387925 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (1091 / 3139 : ℝ) ^ (i + 1) / (i + 1)) -
        (1091 / 3139 : ℝ) ^ (12 + 1) / (1 - 1091 / 3139) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (1091 / 3139 : ℝ) ^ (i + 1) / (i + 1)) +
      (1091 / 3139 : ℝ) ^ (12 + 1) / (1 - 1091 / 3139) ≤ 0.4270421033 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3139 : ℝ) - log 2048 = -log (1 - 1091 / 3139) := by
    rw [show (1 : ℝ) - 1091 / 3139 = 2048 / 3139 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3159` enclosed, from `11 log 2 - log (1 - 1111/3159)`. -/
private lemma lg_3159 : (8.0580107996 : ℝ) ≤ log (3159 : ℝ) ∧ log (3159 : ℝ) ≤ 8.0580108017 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 1111 / 3159) (by norm_num) (by norm_num) 20
  have hq3 : (0.4333918141 : ℝ) ≤
      (∑ i ∈ Finset.range 20, (1111 / 3159 : ℝ) ^ (i + 1) / (i + 1)) -
        (1111 / 3159 : ℝ) ^ (20 + 1) / (1 - 1111 / 3159) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 20, (1111 / 3159 : ℝ) ^ (i + 1) / (i + 1)) +
      (1111 / 3159 : ℝ) ^ (20 + 1) / (1 - 1111 / 3159) ≤ 0.4333918151 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3159 : ℝ) - log 2048 = -log (1 - 1111 / 3159) := by
    rw [show (1 : ℝ) - 1111 / 3159 = 2048 / 3159 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `log 3162` enclosed, from `11 log 2 - log (1 - 1114/3162)`. -/
private lemma lg_3162 : (8.0589578806 : ℝ) ≤ log (3162 : ℝ) ∧ log (3162 : ℝ) ≤ 8.0589618598 := by
  have ha : log (2048 : ℝ) = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hL1, hL2⟩ := log_two_encl
  obtain ⟨hq1, hq2⟩ := neglog_one_sub (x := 1114 / 3162) (by norm_num) (by norm_num) 12
  have hq3 : (0.4343388951 : ℝ) ≤
      (∑ i ∈ Finset.range 12, (1114 / 3162 : ℝ) ^ (i + 1) / (i + 1)) -
        (1114 / 3162 : ℝ) ^ (12 + 1) / (1 - 1114 / 3162) := by
    norm_num [Finset.sum_range_succ]
  have hq4 : (∑ i ∈ Finset.range 12, (1114 / 3162 : ℝ) ^ (i + 1) / (i + 1)) +
      (1114 / 3162 : ℝ) ^ (12 + 1) / (1 - 1114 / 3162) ≤ 0.4343428732 := by
    norm_num [Finset.sum_range_succ]
  have hq : log (3162 : ℝ) - log 2048 = -log (1 - 1114 / 3162) := by
    rw [show (1 : ℝ) - 1114 / 3162 = 2048 / 3162 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith
/-- `√2659 ≥ 51.565492`. -/
private lemma sq_2659 : (51.565492 : ℝ) ≤ sqrt (2659 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2659 / √2659 ≤ 0.1529260187`. -/
private lemma Ff_2659 : log (2659 : ℝ) / sqrt (2659 : ℝ) ≤ (0.1529260187 : ℝ) := by
  have h1 := (lg_2659).2
  have h2 := sq_2659
  have h3 : (0 : ℝ) < sqrt (2659 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1529260187 : ℝ) * 51.565492 ≤ (0.1529260187 : ℝ) * sqrt (2659 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.8857053917 : ℝ) ≤ (0.1529260187 : ℝ) * 51.565492 := by norm_num
  linarith
/-- `√2679 ≥ 51.759057`. -/
private lemma sq_2679 : (51.759057 : ℝ) ≤ sqrt (2679 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2679 / √2679 ≤ 0.1524988927`. -/
private lemma Ff_2679 : log (2679 : ℝ) / sqrt (2679 : ℝ) ≤ (0.1524988927 : ℝ) := by
  have h1 := (lg_2679).2
  have h2 := sq_2679
  have h3 : (0 : ℝ) < sqrt (2679 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1524988927 : ℝ) * 51.759057 ≤ (0.1524988927 : ℝ) * sqrt (2679 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.8931988783 : ℝ) ≤ (0.1524988927 : ℝ) * 51.759057 := by norm_num
  linarith
/-- `√2699 ≥ 51.951900`. -/
private lemma sq_2699 : (51.951900 : ℝ) ≤ sqrt (2699 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2699 / √2699 ≤ 0.1520759900`. -/
private lemma Ff_2699 : log (2699 : ℝ) / sqrt (2699 : ℝ) ≤ (0.1520759901 : ℝ) := by
  have h1 := (lg_2699).2
  have h2 := sq_2699
  have h3 : (0 : ℝ) < sqrt (2699 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1520759901 : ℝ) * 51.951900 ≤ (0.1520759901 : ℝ) * sqrt (2699 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9006366249 : ℝ) ≤ (0.1520759901 : ℝ) * 51.951900 := by norm_num
  linarith
/-- `√2719 ≥ 52.144031`. -/
private lemma sq_2719 : (52.144031 : ℝ) ≤ sqrt (2719 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2719 / √2719 ≤ 0.1516572331`. -/
private lemma Ff_2719 : log (2719 : ℝ) / sqrt (2719 : ℝ) ≤ (0.1516572331 : ℝ) := by
  have h1 := (lg_2719).2
  have h2 := sq_2719
  have h3 : (0 : ℝ) < sqrt (2719 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1516572331 : ℝ) * 52.144031 ≤ (0.1516572331 : ℝ) * sqrt (2719 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9080194605 : ℝ) ≤ (0.1516572331 : ℝ) * 52.144031 := by norm_num
  linarith
/-- `√2739 ≥ 52.335456`. -/
private lemma sq_2739 : (52.335456 : ℝ) ≤ sqrt (2739 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2739 / √2739 ≤ 0.1512425571`. -/
private lemma Ff_2739 : log (2739 : ℝ) / sqrt (2739 : ℝ) ≤ (0.1512425571 : ℝ) := by
  have h1 := (lg_2739).2
  have h2 := sq_2739
  have h3 : (0 : ℝ) < sqrt (2739 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1512425571 : ℝ) * 52.335456 ≤ (0.1512425571 : ℝ) * sqrt (2739 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9153481904 : ℝ) ≤ (0.1512425571 : ℝ) * 52.335456 := by norm_num
  linarith
/-- `√2759 ≥ 52.526183`. -/
private lemma sq_2759 : (52.526183 : ℝ) ≤ sqrt (2759 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2759 / √2759 ≤ 0.1508318928`. -/
private lemma Ff_2759 : log (2759 : ℝ) / sqrt (2759 : ℝ) ≤ (0.1508318928 : ℝ) := by
  have h1 := (lg_2759).2
  have h2 := sq_2759
  have h3 : (0 : ℝ) < sqrt (2759 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1508318928 : ℝ) * 52.526183 ≤ (0.1508318928 : ℝ) * sqrt (2759 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9226236022 : ℝ) ≤ (0.1508318928 : ℝ) * 52.526183 := by norm_num
  linarith
/-- `√2779 ≥ 52.716221`. -/
private lemma sq_2779 : (52.716221 : ℝ) ≤ sqrt (2779 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2779 / √2779 ≤ 0.1504251693`. -/
private lemma Ff_2779 : log (2779 : ℝ) / sqrt (2779 : ℝ) ≤ (0.1504251693 : ℝ) := by
  have h1 := (lg_2779).2
  have h2 := sq_2779
  have h3 : (0 : ℝ) < sqrt (2779 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1504251693 : ℝ) * 52.716221 ≤ (0.1504251693 : ℝ) * sqrt (2779 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9298464664 : ℝ) ≤ (0.1504251693 : ℝ) * 52.716221 := by norm_num
  linarith
/-- `√2799 ≥ 52.905576`. -/
private lemma sq_2799 : (52.905576 : ℝ) ≤ sqrt (2799 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2799 / √2799 ≤ 0.1500223254`. -/
private lemma Ff_2799 : log (2799 : ℝ) / sqrt (2799 : ℝ) ≤ (0.1500223254 : ℝ) := by
  have h1 := (lg_2799).2
  have h2 := sq_2799
  have h3 : (0 : ℝ) < sqrt (2799 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1500223254 : ℝ) * 52.905576 ≤ (0.1500223254 : ℝ) * sqrt (2799 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9370175372 : ℝ) ≤ (0.1500223254 : ℝ) * 52.905576 := by norm_num
  linarith
/-- `√2819 ≥ 53.094255`. -/
private lemma sq_2819 : (53.094255 : ℝ) ≤ sqrt (2819 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2819 / √2819 ≤ 0.1496232983`. -/
private lemma Ff_2819 : log (2819 : ℝ) / sqrt (2819 : ℝ) ≤ (0.1496232983 : ℝ) := by
  have h1 := (lg_2819).2
  have h2 := sq_2819
  have h3 : (0 : ℝ) < sqrt (2819 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1496232983 : ℝ) * 53.094255 ≤ (0.1496232983 : ℝ) * sqrt (2819 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9441375526 : ℝ) ≤ (0.1496232983 : ℝ) * 53.094255 := by norm_num
  linarith
/-- `√2839 ≥ 53.282267`. -/
private lemma sq_2839 : (53.282267 : ℝ) ≤ sqrt (2839 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2839 / √2839 ≤ 0.1492280206`. -/
private lemma Ff_2839 : log (2839 : ℝ) / sqrt (2839 : ℝ) ≤ (0.1492280206 : ℝ) := by
  have h1 := (lg_2839).2
  have h2 := sq_2839
  have h3 : (0 : ℝ) < sqrt (2839 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1492280206 : ℝ) * 53.282267 ≤ (0.1492280206 : ℝ) * sqrt (2839 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9512072351 : ℝ) ≤ (0.1492280206 : ℝ) * 53.282267 := by norm_num
  linarith
/-- `√2859 ≥ 53.469617`. -/
private lemma sq_2859 : (53.469617 : ℝ) ≤ sqrt (2859 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2859 / √2859 ≤ 0.1488364372`. -/
private lemma Ff_2859 : log (2859 : ℝ) / sqrt (2859 : ℝ) ≤ (0.1488364372 : ℝ) := by
  have h1 := (lg_2859).2
  have h2 := sq_2859
  have h3 : (0 : ℝ) < sqrt (2859 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1488364372 : ℝ) * 53.469617 ≤ (0.1488364372 : ℝ) * sqrt (2859 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9582272922 : ℝ) ≤ (0.1488364372 : ℝ) * 53.469617 := by norm_num
  linarith
/-- `√2879 ≥ 53.656313`. -/
private lemma sq_2879 : (53.656313 : ℝ) ≤ sqrt (2879 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2879 / √2879 ≤ 0.1484484858`. -/
private lemma Ff_2879 : log (2879 : ℝ) / sqrt (2879 : ℝ) ≤ (0.1484484858 : ℝ) := by
  have h1 := (lg_2879).2
  have h2 := sq_2879
  have h3 : (0 : ℝ) < sqrt (2879 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1484484858 : ℝ) * 53.656313 ≤ (0.1484484858 : ℝ) * sqrt (2879 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9651984166 : ℝ) ≤ (0.1484484858 : ℝ) * 53.656313 := by norm_num
  linarith
/-- `√2899 ≥ 53.842362`. -/
private lemma sq_2899 : (53.842362 : ℝ) ≤ sqrt (2899 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2899 / √2899 ≤ 0.1480641078`. -/
private lemma Ff_2899 : log (2899 : ℝ) / sqrt (2899 : ℝ) ≤ (0.1480641078 : ℝ) := by
  have h1 := (lg_2899).2
  have h2 := sq_2899
  have h3 : (0 : ℝ) < sqrt (2899 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1480641078 : ℝ) * 53.842362 ≤ (0.1480641078 : ℝ) * sqrt (2899 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9721212868 : ℝ) ≤ (0.1480641078 : ℝ) * 53.842362 := by norm_num
  linarith
/-- `√2919 ≥ 54.027770`. -/
private lemma sq_2919 : (54.027770 : ℝ) ≤ sqrt (2919 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2919 / √2919 ≤ 0.1476832483`. -/
private lemma Ff_2919 : log (2919 : ℝ) / sqrt (2919 : ℝ) ≤ (0.1476832483 : ℝ) := by
  have h1 := (lg_2919).2
  have h2 := sq_2919
  have h3 : (0 : ℝ) < sqrt (2919 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1476832483 : ℝ) * 54.027770 ≤ (0.1476832483 : ℝ) * sqrt (2919 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9789965673 : ℝ) ≤ (0.1476832483 : ℝ) * 54.027770 := by norm_num
  linarith
/-- `√2939 ≥ 54.212544`. -/
private lemma sq_2939 : (54.212544 : ℝ) ≤ sqrt (2939 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2939 / √2939 ≤ 0.1473058507`. -/
private lemma Ff_2939 : log (2939 : ℝ) / sqrt (2939 : ℝ) ≤ (0.1473058507 : ℝ) := by
  have h1 := (lg_2939).2
  have h2 := sq_2939
  have h3 : (0 : ℝ) < sqrt (2939 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1473058507 : ℝ) * 54.212544 ≤ (0.1473058507 : ℝ) * sqrt (2939 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9858249095 : ℝ) ≤ (0.1473058507 : ℝ) * 54.212544 := by norm_num
  linarith
/-- `√2959 ≥ 54.396691`. -/
private lemma sq_2959 : (54.396691 : ℝ) ≤ sqrt (2959 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2959 / √2959 ≤ 0.1469318594`. -/
private lemma Ff_2959 : log (2959 : ℝ) / sqrt (2959 : ℝ) ≤ (0.1469318594 : ℝ) := by
  have h1 := (lg_2959).2
  have h2 := sq_2959
  have h3 : (0 : ℝ) < sqrt (2959 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1469318594 : ℝ) * 54.396691 ≤ (0.1469318594 : ℝ) * sqrt (2959 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9926069514 : ℝ) ≤ (0.1469318594 : ℝ) * 54.396691 := by norm_num
  linarith
/-- `√2979 ≥ 54.580216`. -/
private lemma sq_2979 : (54.580216 : ℝ) ≤ sqrt (2979 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2979 / √2979 ≤ 0.1465612251`. -/
private lemma Ff_2979 : log (2979 : ℝ) / sqrt (2979 : ℝ) ≤ (0.1465612251 : ℝ) := by
  have h1 := (lg_2979).2
  have h2 := sq_2979
  have h3 : (0 : ℝ) < sqrt (2979 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1465612251 : ℝ) * 54.580216 ≤ (0.1465612251 : ℝ) * sqrt (2979 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (7.9993433183 : ℝ) ≤ (0.1465612251 : ℝ) * 54.580216 := by norm_num
  linarith
/-- `√2999 ≥ 54.763126`. -/
private lemma sq_2999 : (54.763126 : ℝ) ≤ sqrt (2999 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 2999 / √2999 ≤ 0.1461938938`. -/
private lemma Ff_2999 : log (2999 : ℝ) / sqrt (2999 : ℝ) ≤ (0.1461938938 : ℝ) := by
  have h1 := (lg_2999).2
  have h2 := sq_2999
  have h3 : (0 : ℝ) < sqrt (2999 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1461938938 : ℝ) * 54.763126 ≤ (0.1461938938 : ℝ) * sqrt (2999 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0060346235 : ℝ) ≤ (0.1461938938 : ℝ) * 54.763126 := by norm_num
  linarith
/-- `√3019 ≥ 54.945427`. -/
private lemma sq_3019 : (54.945427 : ℝ) ≤ sqrt (3019 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3019 / √3019 ≤ 0.1458298153`. -/
private lemma Ff_3019 : log (3019 : ℝ) / sqrt (3019 : ℝ) ≤ (0.1458298153 : ℝ) := by
  have h1 := (lg_3019).2
  have h2 := sq_3019
  have h3 : (0 : ℝ) < sqrt (3019 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1458298153 : ℝ) * 54.945427 ≤ (0.1458298153 : ℝ) * sqrt (3019 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0126814679 : ℝ) ≤ (0.1458298153 : ℝ) * 54.945427 := by norm_num
  linarith
/-- `√3039 ≥ 55.127125`. -/
private lemma sq_3039 : (55.127125 : ℝ) ≤ sqrt (3039 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3039 / √3039 ≤ 0.1454689401`. -/
private lemma Ff_3039 : log (3039 : ℝ) / sqrt (3039 : ℝ) ≤ (0.1454689401 : ℝ) := by
  have h1 := (lg_3039).2
  have h2 := sq_3039
  have h3 : (0 : ℝ) < sqrt (3039 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1454689401 : ℝ) * 55.127125 ≤ (0.1454689401 : ℝ) * sqrt (3039 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0192844409 : ℝ) ≤ (0.1454689401 : ℝ) * 55.127125 := by norm_num
  linarith
/-- `√3059 ≥ 55.308227`. -/
private lemma sq_3059 : (55.308227 : ℝ) ≤ sqrt (3059 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3059 / √3059 ≤ 0.1451112169`. -/
private lemma Ff_3059 : log (3059 : ℝ) / sqrt (3059 : ℝ) ≤ (0.1451112169 : ℝ) := by
  have h1 := (lg_3059).2
  have h2 := sq_3059
  have h3 : (0 : ℝ) < sqrt (3059 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1451112169 : ℝ) * 55.308227 ≤ (0.1451112169 : ℝ) * sqrt (3059 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0258441207 : ℝ) ≤ (0.1451112169 : ℝ) * 55.308227 := by norm_num
  linarith
/-- `√3079 ≥ 55.488737`. -/
private lemma sq_3079 : (55.488737 : ℝ) ≤ sqrt (3079 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3079 / √3079 ≤ 0.1447566031`. -/
private lemma Ff_3079 : log (3079 : ℝ) / sqrt (3079 : ℝ) ≤ (0.1447566031 : ℝ) := by
  have h1 := (lg_3079).2
  have h2 := sq_3079
  have h3 : (0 : ℝ) < sqrt (3079 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1447566031 : ℝ) * 55.488737 ≤ (0.1447566031 : ℝ) * sqrt (3079 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0323610743 : ℝ) ≤ (0.1447566031 : ℝ) * 55.488737 := by norm_num
  linarith
/-- `√3099 ≥ 55.668662`. -/
private lemma sq_3099 : (55.668662 : ℝ) ≤ sqrt (3099 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3099 / √3099 ≤ 0.1444050489`. -/
private lemma Ff_3099 : log (3099 : ℝ) / sqrt (3099 : ℝ) ≤ (0.1444050489 : ℝ) := by
  have h1 := (lg_3099).2
  have h2 := sq_3099
  have h3 : (0 : ℝ) < sqrt (3099 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1444050489 : ℝ) * 55.668662 ≤ (0.1444050489 : ℝ) * sqrt (3099 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0388358581 : ℝ) ≤ (0.1444050489 : ℝ) * 55.668662 := by norm_num
  linarith
/-- `√3119 ≥ 55.848008`. -/
private lemma sq_3119 : (55.848008 : ℝ) ≤ sqrt (3119 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3119 / √3119 ≤ 0.1440565082`. -/
private lemma Ff_3119 : log (3119 : ℝ) / sqrt (3119 : ℝ) ≤ (0.1440565082 : ℝ) := by
  have h1 := (lg_3119).2
  have h2 := sq_3119
  have h3 : (0 : ℝ) < sqrt (3119 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1440565082 : ℝ) * 55.848008 ≤ (0.1440565082 : ℝ) * sqrt (3119 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0452690180 : ℝ) ≤ (0.1440565082 : ℝ) * 55.848008 := by norm_num
  linarith
/-- `√3139 ≥ 56.026779`. -/
private lemma sq_3139 : (56.026779 : ℝ) ≤ sqrt (3139 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3139 / √3139 ≤ 0.1437109403`. -/
private lemma Ff_3139 : log (3139 : ℝ) / sqrt (3139 : ℝ) ≤ (0.1437109403 : ℝ) := by
  have h1 := (lg_3139).2
  have h2 := sq_3139
  have h3 : (0 : ℝ) < sqrt (3139 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1437109403 : ℝ) * 56.026779 ≤ (0.1437109403 : ℝ) * sqrt (3139 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0516610899 : ℝ) ≤ (0.1437109403 : ℝ) * 56.026779 := by norm_num
  linarith
/-- `√3159 ≥ 56.204981`. -/
private lemma sq_3159 : (56.204981 : ℝ) ≤ sqrt (3159 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3159 / √3159 ≤ 0.1433682685`. -/
private lemma Ff_3159 : log (3159 : ℝ) / sqrt (3159 : ℝ) ≤ (0.1433682685 : ℝ) := by
  have h1 := (lg_3159).2
  have h2 := sq_3159
  have h3 : (0 : ℝ) < sqrt (3159 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1433682685 : ℝ) * 56.204981 ≤ (0.1433682685 : ℝ) * sqrt (3159 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0580108017 : ℝ) ≤ (0.1433682685 : ℝ) * 56.204981 := by norm_num
  linarith
/-- `√3162 ≥ 56.231663`. -/
private lemma sq_3162 : (56.231663 : ℝ) ≤ sqrt (3162 : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- `log 3162 / √3162 ≤ 0.1433171532`. -/
private lemma Ff_3162 : log (3162 : ℝ) / sqrt (3162 : ℝ) ≤ (0.1433171532 : ℝ) := by
  have h1 := (lg_3162).2
  have h2 := sq_3162
  have h3 : (0 : ℝ) < sqrt (3162 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (0.1433171532 : ℝ) * 56.231663 ≤ (0.1433171532 : ℝ) * sqrt (3162 : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [div_le_iff₀ h3]
  have hkey : (8.0589618598 : ℝ) ≤ (0.1433171532 : ℝ) * 56.231663 := by norm_num
  linarith

/-! #### `li` at the block starts -/

/-- `li 2659 ≥ 399.8436`, from `liPV 2657 ≥ 399.59` and `1 / log t ≥ 1 / log 2659`. -/
private lemma Lb_0 : (399.843600000 : ℝ) ≤ liPV (2659 : ℝ) := by
  have hb := (lg_2659).2
  have hgl := (lg_2659).1
  have hpos : (0 : ℝ) < log (2659 : ℝ) := by linarith
  have hs : (0.126811737229 : ℝ) ≤ 1 / log (2659 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2657 : ℝ)) (b := (2659 : ℝ)) (C := (399.59 : ℝ))
    (s := (0.126811737229 : ℝ)) (by norm_num) (by norm_num) liPV_2657_encl.1 hs
    (2659 : ℝ) (by norm_num) (by norm_num)
  linarith

/-- `li 2659 ≤ 399.864130`, from `liPV 2657 ≤ 399.61` and `liPV_incr`. -/
private lemma Cb_0 : liPV (2659 : ℝ) ≤ (399.864130000 : ℝ) := by
  have h := liPV_incr (2659 : ℝ) (by norm_num)
  have h2 := liPV_2657_encl.2
  have h3 : ((2659 : ℝ) - 2657) / 7.87 = 2 / 7.87 := by norm_num
  rw [h3] at h
  linarith
/-- `li 2679 ≤ 402.400364745`, carried from `li 2659 ≤ 399.864130000`. -/
private lemma Cb_1 : liPV (2679 : ℝ) ≤ (402.400364745 : ℝ) := by
  have hl := (lg_2659).1
  have hpos : (0 : ℝ) < log (2659 : ℝ) := by linarith
  have hs : 1 / log (2659 : ℝ) ≤ (0.126811737249 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2659 : ℝ)) (C := (399.864130000 : ℝ)) (s := (0.126811737249 : ℝ))
    (by norm_num) Cb_0 hs (2679 : ℝ) (by norm_num)
  have h2 : (399.864130000 : ℝ) + ((2679 : ℝ) - 2659) * (0.126811737249 : ℝ) ≤ (402.400364745 : ℝ) := by
    norm_num
  linarith

/-- `402.377426944 ≤ li 2679`, carried from `399.843600000 ≤ li 2659`. -/
private lemma Lb_1 : (402.377426944 : ℝ) ≤ liPV (2679 : ℝ) := by
  have hh := (lg_2679).2
  have hgl := (lg_2679).1
  have hpos : (0 : ℝ) < log (2679 : ℝ) := by linarith
  have hs : (0.126691347249 : ℝ) ≤ 1 / log (2679 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2659 : ℝ)) (b := (2679 : ℝ)) (C := (399.843600000 : ℝ))
    (s := (0.126691347249 : ℝ)) (by norm_num) (by norm_num) Lb_0 hs (2679 : ℝ) (by norm_num) (by norm_num)
  have h2 : (399.843600000 : ℝ) + ((2679 : ℝ) - 2659) * (0.126691347249 : ℝ) ≥ (402.377426944 : ℝ) := by
    norm_num
  linarith
/-- `li 2699 ≤ 404.934191697`, carried from `li 2679 ≤ 402.400364745`. -/
private lemma Cb_2 : liPV (2699 : ℝ) ≤ (404.934191697 : ℝ) := by
  have hl := (lg_2679).1
  have hpos : (0 : ℝ) < log (2679 : ℝ) := by linarith
  have hs : 1 / log (2679 : ℝ) ≤ (0.126691347557 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2679 : ℝ)) (C := (402.400364745 : ℝ)) (s := (0.126691347557 : ℝ))
    (by norm_num) Cb_1 hs (2699 : ℝ) (by norm_num)
  have h2 : (402.400364745 : ℝ) + ((2699 : ℝ) - 2679) * (0.126691347557 : ℝ) ≤ (404.934191697 : ℝ) := by
    norm_num
  linarith

/-- `404.908868517 ≤ li 2699`, carried from `402.377426944 ≤ li 2679`. -/
private lemma Lb_2 : (404.908868516 : ℝ) ≤ liPV (2699 : ℝ) := by
  have hh := (lg_2699).2
  have hgl := (lg_2699).1
  have hpos : (0 : ℝ) < log (2699 : ℝ) := by linarith
  have hs : (0.126572078615 : ℝ) ≤ 1 / log (2699 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2679 : ℝ)) (b := (2699 : ℝ)) (C := (402.377426944 : ℝ))
    (s := (0.126572078615 : ℝ)) (by norm_num) (by norm_num) Lb_1 hs (2699 : ℝ) (by norm_num) (by norm_num)
  have h2 : (402.377426944 : ℝ) + ((2699 : ℝ) - 2679) * (0.126572078615 : ℝ) ≥ (404.908868516 : ℝ) := by
    norm_num
  linarith
/-- `li 2719 ≤ 407.465633277`, carried from `li 2699 ≤ 404.934191697`. -/
private lemma Cb_3 : liPV (2719 : ℝ) ≤ (407.465633278 : ℝ) := by
  have hl := (lg_2699).1
  have hpos : (0 : ℝ) < log (2699 : ℝ) := by linarith
  have hs : 1 / log (2699 : ℝ) ≤ (0.126572079029 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2699 : ℝ)) (C := (404.934191697 : ℝ)) (s := (0.126572079029 : ℝ))
    (by norm_num) Cb_2 hs (2719 : ℝ) (by norm_num)
  have h2 : (404.934191697 : ℝ) + ((2719 : ℝ) - 2699) * (0.126572079029 : ℝ) ≤ (407.465633278 : ℝ) := by
    norm_num
  linarith

/-- `407.437946764 ≤ li 2719`, carried from `404.908868517 ≤ li 2699`. -/
private lemma Lb_3 : (407.437946763 : ℝ) ≤ liPV (2719 : ℝ) := by
  have hh := (lg_2719).2
  have hgl := (lg_2719).1
  have hpos : (0 : ℝ) < log (2719 : ℝ) := by linarith
  have hs : (0.126453912383 : ℝ) ≤ 1 / log (2719 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2699 : ℝ)) (b := (2719 : ℝ)) (C := (404.908868516 : ℝ))
    (s := (0.126453912383 : ℝ)) (by norm_num) (by norm_num) Lb_2 hs (2719 : ℝ) (by norm_num) (by norm_num)
  have h2 : (404.908868516 : ℝ) + ((2719 : ℝ) - 2699) * (0.126453912383 : ℝ) ≥ (407.437946763 : ℝ) := by
    norm_num
  linarith
/-- `li 2739 ≤ 409.994711536`, carried from `li 2719 ≤ 407.465633277`. -/
private lemma Cb_4 : liPV (2739 : ℝ) ≤ (409.994711537 : ℝ) := by
  have hl := (lg_2719).1
  have hpos : (0 : ℝ) < log (2719 : ℝ) := by linarith
  have hs : 1 / log (2719 : ℝ) ≤ (0.126453912939 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2719 : ℝ)) (C := (407.465633278 : ℝ)) (s := (0.126453912939 : ℝ))
    (by norm_num) Cb_3 hs (2739 : ℝ) (by norm_num)
  have h2 : (407.465633278 : ℝ) + ((2739 : ℝ) - 2719) * (0.126453912939 : ℝ) ≤ (409.994711537 : ℝ) := by
    norm_num
  linarith

/-- `409.964683368 ≤ li 2739`, carried from `407.437946764 ≤ li 2719`. -/
private lemma Lb_4 : (409.964683366 : ℝ) ≤ liPV (2739 : ℝ) := by
  have hh := (lg_2739).2
  have hgl := (lg_2739).1
  have hpos : (0 : ℝ) < log (2739 : ℝ) := by linarith
  have hs : (0.126336830159 : ℝ) ≤ 1 / log (2739 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2719 : ℝ)) (b := (2739 : ℝ)) (C := (407.437946763 : ℝ))
    (s := (0.126336830159 : ℝ)) (by norm_num) (by norm_num) Lb_3 hs (2739 : ℝ) (by norm_num) (by norm_num)
  have h2 : (407.437946763 : ℝ) + ((2739 : ℝ) - 2719) * (0.126336830159 : ℝ) ≥ (409.964683366 : ℝ) := by
    norm_num
  linarith
/-- `li 2759 ≤ 412.521448154`, carried from `li 2739 ≤ 409.994711536`. -/
private lemma Cb_5 : liPV (2759 : ℝ) ≤ (412.521448155 : ℝ) := by
  have hl := (lg_2739).1
  have hpos : (0 : ℝ) < log (2739 : ℝ) := by linarith
  have hs : 1 / log (2739 : ℝ) ≤ (0.126336830896 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2739 : ℝ)) (C := (409.994711537 : ℝ)) (s := (0.126336830896 : ℝ))
    (by norm_num) Cb_4 hs (2759 : ℝ) (by norm_num)
  have h2 : (409.994711537 : ℝ) + ((2759 : ℝ) - 2739) * (0.126336830896 : ℝ) ≤ (412.521448155 : ℝ) := by
    norm_num
  linarith

/-- `412.489099647 ≤ li 2759`, carried from `409.964683368 ≤ li 2739`. -/
private lemma Lb_5 : (412.489099645 : ℝ) ≤ liPV (2759 : ℝ) := by
  have hh := (lg_2759).2
  have hgl := (lg_2759).1
  have hpos : (0 : ℝ) < log (2759 : ℝ) := by linarith
  have hs : (0.126220813987 : ℝ) ≤ 1 / log (2759 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2739 : ℝ)) (b := (2759 : ℝ)) (C := (409.964683366 : ℝ))
    (s := (0.126220813987 : ℝ)) (by norm_num) (by norm_num) Lb_4 hs (2759 : ℝ) (by norm_num) (by norm_num)
  have h2 : (409.964683366 : ℝ) + ((2759 : ℝ) - 2739) * (0.126220813987 : ℝ) ≥ (412.489099645 : ℝ) := by
    norm_num
  linarith
/-- `li 2779 ≤ 415.045864453`, carried from `li 2759 ≤ 412.521448154`. -/
private lemma Cb_6 : liPV (2779 : ℝ) ≤ (415.045864455 : ℝ) := by
  have hl := (lg_2759).1
  have hpos : (0 : ℝ) < log (2759 : ℝ) := by linarith
  have hs : 1 / log (2759 : ℝ) ≤ (0.126220814957 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2759 : ℝ)) (C := (412.521448155 : ℝ)) (s := (0.126220814957 : ℝ))
    (by norm_num) Cb_5 hs (2779 : ℝ) (by norm_num)
  have h2 : (412.521448155 : ℝ) + ((2779 : ℝ) - 2759) * (0.126220814957 : ℝ) ≤ (415.045864455 : ℝ) := by
    norm_num
  linarith

/-- `415.011216574 ≤ li 2779`, carried from `412.489099647 ≤ li 2759`. -/
private lemma Lb_6 : (415.011216571 : ℝ) ≤ liPV (2779 : ℝ) := by
  have hh := (lg_2779).2
  have hgl := (lg_2779).1
  have hpos : (0 : ℝ) < log (2779 : ℝ) := by linarith
  have hs : (0.126105846339 : ℝ) ≤ 1 / log (2779 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2759 : ℝ)) (b := (2779 : ℝ)) (C := (412.489099645 : ℝ))
    (s := (0.126105846339 : ℝ)) (by norm_num) (by norm_num) Lb_5 hs (2779 : ℝ) (by norm_num) (by norm_num)
  have h2 : (412.489099645 : ℝ) + ((2779 : ℝ) - 2759) * (0.126105846339 : ℝ) ≥ (415.011216571 : ℝ) := by
    norm_num
  linarith
/-- `li 2799 ≤ 417.567981405`, carried from `li 2779 ≤ 415.045864453`. -/
private lemma Cb_7 : liPV (2799 : ℝ) ≤ (417.567981408 : ℝ) := by
  have hl := (lg_2779).1
  have hpos : (0 : ℝ) < log (2779 : ℝ) := by linarith
  have hs : 1 / log (2779 : ℝ) ≤ (0.126105847606 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2779 : ℝ)) (C := (415.045864455 : ℝ)) (s := (0.126105847606 : ℝ))
    (by norm_num) Cb_6 hs (2799 : ℝ) (by norm_num)
  have h2 : (415.045864455 : ℝ) + ((2799 : ℝ) - 2779) * (0.126105847606 : ℝ) ≤ (417.567981408 : ℝ) := by
    norm_num
  linarith

/-- `417.531054776 ≤ li 2799`, carried from `415.011216574 ≤ li 2779`. -/
private lemma Lb_7 : (417.531054772 : ℝ) ≤ liPV (2799 : ℝ) := by
  have hh := (lg_2799).2
  have hgl := (lg_2799).1
  have hpos : (0 : ℝ) < log (2799 : ℝ) := by linarith
  have hs : (0.125991910098 : ℝ) ≤ 1 / log (2799 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2779 : ℝ)) (b := (2799 : ℝ)) (C := (415.011216571 : ℝ))
    (s := (0.125991910098 : ℝ)) (by norm_num) (by norm_num) Lb_6 hs (2799 : ℝ) (by norm_num) (by norm_num)
  have h2 : (415.011216571 : ℝ) + ((2799 : ℝ) - 2779) * (0.125991910098 : ℝ) ≥ (417.531054772 : ℝ) := by
    norm_num
  linarith
/-- `li 2819 ≤ 420.087819640`, carried from `li 2799 ≤ 417.567981405`. -/
private lemma Cb_8 : liPV (2819 : ℝ) ≤ (420.087819643 : ℝ) := by
  have hl := (lg_2799).1
  have hpos : (0 : ℝ) < log (2799 : ℝ) := by linarith
  have hs : 1 / log (2799 : ℝ) ≤ (0.125991911739 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2799 : ℝ)) (C := (417.567981408 : ℝ)) (s := (0.125991911739 : ℝ))
    (by norm_num) Cb_7 hs (2819 : ℝ) (by norm_num)
  have h2 : (417.567981408 : ℝ) + ((2819 : ℝ) - 2799) * (0.125991911739 : ℝ) ≤ (420.087819643 : ℝ) := by
    norm_num
  linarith

/-- `420.048634547 ≤ li 2819`, carried from `417.531054776 ≤ li 2799`. -/
private lemma Lb_8 : (420.048634542 : ℝ) ≤ liPV (2819 : ℝ) := by
  have hh := (lg_2819).2
  have hgl := (lg_2819).1
  have hpos : (0 : ℝ) < log (2819 : ℝ) := by linarith
  have hs : (0.125878988547 : ℝ) ≤ 1 / log (2819 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2799 : ℝ)) (b := (2819 : ℝ)) (C := (417.531054772 : ℝ))
    (s := (0.125878988547 : ℝ)) (by norm_num) (by norm_num) Lb_7 hs (2819 : ℝ) (by norm_num) (by norm_num)
  have h2 : (417.531054772 : ℝ) + ((2819 : ℝ) - 2799) * (0.125878988547 : ℝ) ≥ (420.048634542 : ℝ) := by
    norm_num
  linarith
/-- `li 2839 ≤ 422.605399453`, carried from `li 2819 ≤ 420.087819640`. -/
private lemma Cb_9 : liPV (2839 : ℝ) ≤ (422.605399457 : ℝ) := by
  have hl := (lg_2819).1
  have hpos : (0 : ℝ) < log (2819 : ℝ) := by linarith
  have hs : 1 / log (2819 : ℝ) ≤ (0.125878990657 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2819 : ℝ)) (C := (420.087819643 : ℝ)) (s := (0.125878990657 : ℝ))
    (by norm_num) Cb_8 hs (2839 : ℝ) (by norm_num)
  have h2 : (420.087819643 : ℝ) + ((2839 : ℝ) - 2819) * (0.125878990657 : ℝ) ≤ (422.605399457 : ℝ) := by
    norm_num
  linarith

/-- `422.563975854 ≤ li 2839`, carried from `420.048634547 ≤ li 2819`. -/
private lemma Lb_9 : (422.563975849 : ℝ) ≤ liPV (2839 : ℝ) := by
  have hh := (lg_2839).2
  have hgl := (lg_2839).1
  have hpos : (0 : ℝ) < log (2839 : ℝ) := by linarith
  have hs : (0.125767065354 : ℝ) ≤ 1 / log (2839 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2819 : ℝ)) (b := (2839 : ℝ)) (C := (420.048634542 : ℝ))
    (s := (0.125767065354 : ℝ)) (by norm_num) (by norm_num) Lb_8 hs (2839 : ℝ) (by norm_num) (by norm_num)
  have h2 : (420.048634542 : ℝ) + ((2839 : ℝ) - 2819) * (0.125767065354 : ℝ) ≥ (422.563975849 : ℝ) := by
    norm_num
  linarith
/-- `li 2859 ≤ 425.120740814`, carried from `li 2839 ≤ 422.605399453`. -/
private lemma Cb_10 : liPV (2859 : ℝ) ≤ (425.120740818 : ℝ) := by
  have hl := (lg_2839).1
  have hpos : (0 : ℝ) < log (2839 : ℝ) := by linarith
  have hs : 1 / log (2839 : ℝ) ≤ (0.125767068049 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2839 : ℝ)) (C := (422.605399457 : ℝ)) (s := (0.125767068049 : ℝ))
    (by norm_num) Cb_9 hs (2859 : ℝ) (by norm_num)
  have h2 : (422.605399457 : ℝ) + ((2859 : ℝ) - 2839) * (0.125767068049 : ℝ) ≤ (425.120740818 : ℝ) := by
    norm_num
  linarith

/-- `425.077098346 ≤ li 2859`, carried from `422.563975854 ≤ li 2839`. -/
private lemma Lb_10 : (425.077098340 : ℝ) ≤ liPV (2859 : ℝ) := by
  have hh := (lg_2859).2
  have hgl := (lg_2859).1
  have hpos : (0 : ℝ) < log (2859 : ℝ) := by linarith
  have hs : (0.125656124570 : ℝ) ≤ 1 / log (2859 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2839 : ℝ)) (b := (2859 : ℝ)) (C := (422.563975849 : ℝ))
    (s := (0.125656124570 : ℝ)) (by norm_num) (by norm_num) Lb_9 hs (2859 : ℝ) (by norm_num) (by norm_num)
  have h2 : (422.563975849 : ℝ) + ((2859 : ℝ) - 2839) * (0.125656124570 : ℝ) ≥ (425.077098340 : ℝ) := by
    norm_num
  linarith
/-- `li 2879 ≤ 427.633863374`, carried from `li 2859 ≤ 425.120740814`. -/
private lemma Cb_11 : liPV (2879 : ℝ) ≤ (427.633863378 : ℝ) := by
  have hl := (lg_2859).1
  have hpos : (0 : ℝ) < log (2859 : ℝ) := by linarith
  have hs : 1 / log (2859 : ℝ) ≤ (0.125656127984 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2859 : ℝ)) (C := (425.120740818 : ℝ)) (s := (0.125656127984 : ℝ))
    (by norm_num) Cb_10 hs (2879 : ℝ) (by norm_num)
  have h2 : (425.120740818 : ℝ) + ((2879 : ℝ) - 2859) * (0.125656127984 : ℝ) ≤ (427.633863378 : ℝ) := by
    norm_num
  linarith

/-- `427.588021358 ≤ li 2879`, carried from `425.077098346 ≤ li 2859`. -/
private lemma Lb_11 : (427.588021352 : ℝ) ≤ liPV (2879 : ℝ) := by
  have hh := (lg_2879).2
  have hgl := (lg_2879).1
  have hpos : (0 : ℝ) < log (2879 : ℝ) := by linarith
  have hs : (0.125546150602 : ℝ) ≤ 1 / log (2879 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2859 : ℝ)) (b := (2879 : ℝ)) (C := (425.077098340 : ℝ))
    (s := (0.125546150602 : ℝ)) (by norm_num) (by norm_num) Lb_10 hs (2879 : ℝ) (by norm_num) (by norm_num)
  have h2 : (425.077098340 : ℝ) + ((2879 : ℝ) - 2859) * (0.125546150602 : ℝ) ≥ (427.588021352 : ℝ) := by
    norm_num
  linarith
/-- `li 2899 ≤ 430.144786472`, carried from `li 2879 ≤ 427.633863374`. -/
private lemma Cb_12 : liPV (2899 : ℝ) ≤ (430.144786476 : ℝ) := by
  have hl := (lg_2879).1
  have hpos : (0 : ℝ) < log (2879 : ℝ) := by linarith
  have hs : 1 / log (2879 : ℝ) ≤ (0.125546154899 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2879 : ℝ)) (C := (427.633863378 : ℝ)) (s := (0.125546154899 : ℝ))
    (by norm_num) Cb_11 hs (2899 : ℝ) (by norm_num)
  have h2 : (427.633863378 : ℝ) + ((2899 : ℝ) - 2879) * (0.125546154899 : ℝ) ≤ (430.144786476 : ℝ) := by
    norm_num
  linarith

/-- `430.096763922 ≤ li 2899`, carried from `427.588021358 ≤ li 2879`. -/
private lemma Lb_12 : (430.096763916 : ℝ) ≤ liPV (2899 : ℝ) := by
  have hh := (lg_2899).2
  have hgl := (lg_2899).1
  have hpos : (0 : ℝ) < log (2899 : ℝ) := by linarith
  have hs : (0.125437128215 : ℝ) ≤ 1 / log (2899 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2879 : ℝ)) (b := (2899 : ℝ)) (C := (427.588021352 : ℝ))
    (s := (0.125437128215 : ℝ)) (by norm_num) (by norm_num) Lb_11 hs (2899 : ℝ) (by norm_num) (by norm_num)
  have h2 : (427.588021352 : ℝ) + ((2899 : ℝ) - 2879) * (0.125437128215 : ℝ) ≥ (430.096763916 : ℝ) := by
    norm_num
  linarith
/-- `li 2919 ≤ 432.653529143`, carried from `li 2899 ≤ 430.144786472`. -/
private lemma Cb_13 : liPV (2919 : ℝ) ≤ (432.653529148 : ℝ) := by
  have hl := (lg_2899).1
  have hpos : (0 : ℝ) < log (2899 : ℝ) := by linarith
  have hs : 1 / log (2899 : ℝ) ≤ (0.125437133588 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2899 : ℝ)) (C := (430.144786476 : ℝ)) (s := (0.125437133588 : ℝ))
    (by norm_num) Cb_12 hs (2919 : ℝ) (by norm_num)
  have h2 : (430.144786476 : ℝ) + ((2919 : ℝ) - 2899) * (0.125437133588 : ℝ) ≤ (432.653529148 : ℝ) := by
    norm_num
  linarith

/-- `432.603344772 ≤ li 2919`, carried from `430.096763922 ≤ li 2899`. -/
private lemma Lb_13 : (432.603344766 : ℝ) ≤ liPV (2919 : ℝ) := by
  have hh := (lg_2919).2
  have hgl := (lg_2919).1
  have hpos : (0 : ℝ) < log (2919 : ℝ) := by linarith
  have hs : (0.125329042512 : ℝ) ≤ 1 / log (2919 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2899 : ℝ)) (b := (2919 : ℝ)) (C := (430.096763916 : ℝ))
    (s := (0.125329042512 : ℝ)) (by norm_num) (by norm_num) Lb_12 hs (2919 : ℝ) (by norm_num) (by norm_num)
  have h2 : (430.096763916 : ℝ) + ((2919 : ℝ) - 2899) * (0.125329042512 : ℝ) ≥ (432.603344766 : ℝ) := by
    norm_num
  linarith
/-- `li 2939 ≤ 435.160110127`, carried from `li 2919 ≤ 432.653529143`. -/
private lemma Cb_14 : liPV (2939 : ℝ) ≤ (435.160110132 : ℝ) := by
  have hl := (lg_2919).1
  have hpos : (0 : ℝ) < log (2919 : ℝ) := by linarith
  have hs : 1 / log (2919 : ℝ) ≤ (0.125329049188 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2919 : ℝ)) (C := (432.653529148 : ℝ)) (s := (0.125329049188 : ℝ))
    (by norm_num) Cb_13 hs (2939 : ℝ) (by norm_num)
  have h2 : (432.653529148 : ℝ) + ((2939 : ℝ) - 2919) * (0.125329049188 : ℝ) ≤ (435.160110132 : ℝ) := by
    norm_num
  linarith

/-- `435.107782351 ≤ li 2939`, carried from `432.603344772 ≤ li 2919`. -/
private lemma Lb_14 : (435.107782344 : ℝ) ≤ liPV (2939 : ℝ) := by
  have hh := (lg_2939).2
  have hgl := (lg_2939).1
  have hpos : (0 : ℝ) < log (2939 : ℝ) := by linarith
  have hs : (0.125221878931 : ℝ) ≤ 1 / log (2939 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2919 : ℝ)) (b := (2939 : ℝ)) (C := (432.603344766 : ℝ))
    (s := (0.125221878931 : ℝ)) (by norm_num) (by norm_num) Lb_13 hs (2939 : ℝ) (by norm_num) (by norm_num)
  have h2 : (432.603344766 : ℝ) + ((2939 : ℝ) - 2919) * (0.125221878931 : ℝ) ≥ (435.107782344 : ℝ) := by
    norm_num
  linarith
/-- `li 2959 ≤ 437.664547871`, carried from `li 2939 ≤ 435.160110127`. -/
private lemma Cb_15 : liPV (2959 : ℝ) ≤ (437.664547876 : ℝ) := by
  have hl := (lg_2939).1
  have hpos : (0 : ℝ) < log (2939 : ℝ) := by linarith
  have hs : 1 / log (2939 : ℝ) ≤ (0.125221887175 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2939 : ℝ)) (C := (435.160110132 : ℝ)) (s := (0.125221887175 : ℝ))
    (by norm_num) Cb_14 hs (2959 : ℝ) (by norm_num)
  have h2 : (435.160110132 : ℝ) + ((2959 : ℝ) - 2939) * (0.125221887175 : ℝ) ≤ (437.664547876 : ℝ) := by
    norm_num
  linarith

/-- `437.610094816 ≤ li 2959`, carried from `435.107782351 ≤ li 2939`. -/
private lemma Lb_15 : (437.610094808 : ℝ) ≤ liPV (2959 : ℝ) := by
  have hh := (lg_2959).2
  have hgl := (lg_2959).1
  have hpos : (0 : ℝ) < log (2959 : ℝ) := by linarith
  have hs : (0.125115623235 : ℝ) ≤ 1 / log (2959 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2939 : ℝ)) (b := (2959 : ℝ)) (C := (435.107782344 : ℝ))
    (s := (0.125115623235 : ℝ)) (by norm_num) (by norm_num) Lb_14 hs (2959 : ℝ) (by norm_num) (by norm_num)
  have h2 : (435.107782344 : ℝ) + ((2959 : ℝ) - 2939) * (0.125115623235 : ℝ) ≥ (437.610094808 : ℝ) := by
    norm_num
  linarith
/-- `li 2979 ≤ 440.166860538`, carried from `li 2959 ≤ 437.664547871`. -/
private lemma Cb_16 : liPV (2979 : ℝ) ≤ (440.166860544 : ℝ) := by
  have hl := (lg_2959).1
  have hpos : (0 : ℝ) < log (2959 : ℝ) := by linarith
  have hs : 1 / log (2959 : ℝ) ≤ (0.125115633355 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2959 : ℝ)) (C := (437.664547876 : ℝ)) (s := (0.125115633355 : ℝ))
    (by norm_num) Cb_15 hs (2979 : ℝ) (by norm_num)
  have h2 : (437.664547876 : ℝ) + ((2979 : ℝ) - 2959) * (0.125115633355 : ℝ) ≤ (440.166860544 : ℝ) := by
    norm_num
  linarith

/-- `440.110300046 ≤ li 2979`, carried from `437.610094816 ≤ li 2959`. -/
private lemma Lb_16 : (440.110300037 : ℝ) ≤ liPV (2979 : ℝ) := by
  have hh := (lg_2979).2
  have hgl := (lg_2979).1
  have hpos : (0 : ℝ) < log (2979 : ℝ) := by linarith
  have hs : (0.125010261492 : ℝ) ≤ 1 / log (2979 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2959 : ℝ)) (b := (2979 : ℝ)) (C := (437.610094808 : ℝ))
    (s := (0.125010261492 : ℝ)) (by norm_num) (by norm_num) Lb_15 hs (2979 : ℝ) (by norm_num) (by norm_num)
  have h2 : (437.610094808 : ℝ) + ((2979 : ℝ) - 2959) * (0.125010261492 : ℝ) ≥ (440.110300037 : ℝ) := by
    norm_num
  linarith
/-- `li 2999 ≤ 442.667066014`, carried from `li 2979 ≤ 440.166860538`. -/
private lemma Cb_17 : liPV (2999 : ℝ) ≤ (442.667066021 : ℝ) := by
  have hl := (lg_2979).1
  have hpos : (0 : ℝ) < log (2979 : ℝ) := by linarith
  have hs : 1 / log (2979 : ℝ) ≤ (0.125010273845 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2979 : ℝ)) (C := (440.166860544 : ℝ)) (s := (0.125010273845 : ℝ))
    (by norm_num) Cb_16 hs (2999 : ℝ) (by norm_num)
  have h2 : (440.166860544 : ℝ) + ((2999 : ℝ) - 2979) * (0.125010273845 : ℝ) ≤ (442.667066021 : ℝ) := by
    norm_num
  linarith

/-- `442.608415647 ≤ li 2999`, carried from `440.110300046 ≤ li 2979`. -/
private lemma Lb_17 : (442.608415638 : ℝ) ≤ liPV (2999 : ℝ) := by
  have hh := (lg_2999).2
  have hgl := (lg_2999).1
  have hpos : (0 : ℝ) < log (2999 : ℝ) := by linarith
  have hs : (0.124905780080 : ℝ) ≤ 1 / log (2999 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2979 : ℝ)) (b := (2999 : ℝ)) (C := (440.110300037 : ℝ))
    (s := (0.124905780080 : ℝ)) (by norm_num) (by norm_num) Lb_16 hs (2999 : ℝ) (by norm_num) (by norm_num)
  have h2 : (440.110300037 : ℝ) + ((2999 : ℝ) - 2979) * (0.124905780080 : ℝ) ≥ (442.608415638 : ℝ) := by
    norm_num
  linarith
/-- `li 3019 ≤ 445.165181916`, carried from `li 2999 ≤ 442.667066014`. -/
private lemma Cb_18 : liPV (3019 : ℝ) ≤ (445.165181923 : ℝ) := by
  have hl := (lg_2999).1
  have hpos : (0 : ℝ) < log (2999 : ℝ) := by linarith
  have hs : 1 / log (2999 : ℝ) ≤ (0.124905795079 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (2999 : ℝ)) (C := (442.667066021 : ℝ)) (s := (0.124905795079 : ℝ))
    (by norm_num) Cb_17 hs (3019 : ℝ) (by norm_num)
  have h2 : (442.667066021 : ℝ) + ((3019 : ℝ) - 2999) * (0.124905795079 : ℝ) ≤ (445.165181923 : ℝ) := by
    norm_num
  linarith

/-- `445.104458961 ≤ li 3019`, carried from `442.608415647 ≤ li 2999`. -/
private lemma Lb_18 : (445.104458951 : ℝ) ≤ liPV (3019 : ℝ) := by
  have hh := (lg_3019).2
  have hgl := (lg_3019).1
  have hpos : (0 : ℝ) < log (3019 : ℝ) := by linarith
  have hs : (0.124802165667 : ℝ) ≤ 1 / log (3019 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (2999 : ℝ)) (b := (3019 : ℝ)) (C := (442.608415638 : ℝ))
    (s := (0.124802165667 : ℝ)) (by norm_num) (by norm_num) Lb_17 hs (3019 : ℝ) (by norm_num) (by norm_num)
  have h2 : (442.608415638 : ℝ) + ((3019 : ℝ) - 2999) * (0.124802165667 : ℝ) ≥ (445.104458951 : ℝ) := by
    norm_num
  linarith
/-- `li 3039 ≤ 447.661225592`, carried from `li 3019 ≤ 445.165181916`. -/
private lemma Cb_19 : liPV (3039 : ℝ) ≤ (447.661225599 : ℝ) := by
  have hl := (lg_3019).1
  have hpos : (0 : ℝ) < log (3019 : ℝ) := by linarith
  have hs : 1 / log (3019 : ℝ) ≤ (0.124802183786 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (3019 : ℝ)) (C := (445.165181923 : ℝ)) (s := (0.124802183786 : ℝ))
    (by norm_num) Cb_18 hs (3039 : ℝ) (by norm_num)
  have h2 : (445.165181923 : ℝ) + ((3039 : ℝ) - 3019) * (0.124802183786 : ℝ) ≤ (447.661225599 : ℝ) := by
    norm_num
  linarith

/-- `447.598447065 ≤ li 3039`, carried from `445.104458961 ≤ li 3019`. -/
private lemma Lb_19 : (447.598447055 : ℝ) ≤ liPV (3039 : ℝ) := by
  have hh := (lg_3039).2
  have hgl := (lg_3039).1
  have hpos : (0 : ℝ) < log (3039 : ℝ) := by linarith
  have hs : (0.124699405209 : ℝ) ≤ 1 / log (3039 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (3019 : ℝ)) (b := (3039 : ℝ)) (C := (445.104458951 : ℝ))
    (s := (0.124699405209 : ℝ)) (by norm_num) (by norm_num) Lb_18 hs (3039 : ℝ) (by norm_num) (by norm_num)
  have h2 : (445.104458951 : ℝ) + ((3039 : ℝ) - 3019) * (0.124699405209 : ℝ) ≥ (447.598447055 : ℝ) := by
    norm_num
  linarith
/-- `li 3059 ≤ 450.155214131`, carried from `li 3039 ≤ 447.661225592`. -/
private lemma Cb_20 : liPV (3059 : ℝ) ≤ (450.155214139 : ℝ) := by
  have hl := (lg_3039).1
  have hpos : (0 : ℝ) < log (3039 : ℝ) := by linarith
  have hs : 1 / log (3039 : ℝ) ≤ (0.124699426988 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (3039 : ℝ)) (C := (447.661225599 : ℝ)) (s := (0.124699426988 : ℝ))
    (by norm_num) Cb_19 hs (3059 : ℝ) (by norm_num)
  have h2 : (447.661225599 : ℝ) + ((3059 : ℝ) - 3039) * (0.124699426988 : ℝ) ≤ (450.155214139 : ℝ) := by
    norm_num
  linarith

/-- `450.090396784 ≤ li 3059`, carried from `447.598447065 ≤ li 3039`. -/
private lemma Lb_20 : (450.090396773 : ℝ) ≤ liPV (3059 : ℝ) := by
  have hh := (lg_3059).2
  have hgl := (lg_3059).1
  have hpos : (0 : ℝ) < log (3059 : ℝ) := by linarith
  have hs : (0.124597485941 : ℝ) ≤ 1 / log (3059 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (3039 : ℝ)) (b := (3059 : ℝ)) (C := (447.598447055 : ℝ))
    (s := (0.124597485941 : ℝ)) (by norm_num) (by norm_num) Lb_19 hs (3059 : ℝ) (by norm_num) (by norm_num)
  have h2 : (447.598447055 : ℝ) + ((3059 : ℝ) - 3039) * (0.124597485941 : ℝ) ≥ (450.090396773 : ℝ) := by
    norm_num
  linarith
/-- `li 3079 ≤ 452.647164371`, carried from `li 3059 ≤ 450.155214131`. -/
private lemma Cb_21 : liPV (3079 : ℝ) ≤ (452.647164379 : ℝ) := by
  have hl := (lg_3059).1
  have hpos : (0 : ℝ) < log (3059 : ℝ) := by linarith
  have hs : 1 / log (3059 : ℝ) ≤ (0.124597511994 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (3059 : ℝ)) (C := (450.155214139 : ℝ)) (s := (0.124597511994 : ℝ))
    (by norm_num) Cb_20 hs (3079 : ℝ) (by norm_num)
  have h2 : (450.155214139 : ℝ) + ((3079 : ℝ) - 3059) * (0.124597511994 : ℝ) ≤ (452.647164379 : ℝ) := by
    norm_num
  linarith

/-- `452.580324691 ≤ li 3079`, carried from `450.090396784 ≤ li 3059`. -/
private lemma Lb_21 : (452.580324680 : ℝ) ≤ liPV (3079 : ℝ) := by
  have hh := (lg_3079).2
  have hgl := (lg_3079).1
  have hpos : (0 : ℝ) < log (3079 : ℝ) := by linarith
  have hs : (0.124496395362 : ℝ) ≤ 1 / log (3079 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (3059 : ℝ)) (b := (3079 : ℝ)) (C := (450.090396773 : ℝ))
    (s := (0.124496395362 : ℝ)) (by norm_num) (by norm_num) Lb_20 hs (3079 : ℝ) (by norm_num) (by norm_num)
  have h2 : (450.090396773 : ℝ) + ((3079 : ℝ) - 3059) * (0.124496395362 : ℝ) ≥ (452.580324680 : ℝ) := by
    norm_num
  linarith
/-- `li 3099 ≤ 455.137092899`, carried from `li 3079 ≤ 452.647164371`. -/
private lemma Cb_22 : liPV (3099 : ℝ) ≤ (455.137092907 : ℝ) := by
  have hl := (lg_3079).1
  have hpos : (0 : ℝ) < log (3079 : ℝ) := by linarith
  have hs : 1 / log (3079 : ℝ) ≤ (0.124496426388 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (3079 : ℝ)) (C := (452.647164379 : ℝ)) (s := (0.124496426388 : ℝ))
    (by norm_num) Cb_21 hs (3099 : ℝ) (by norm_num)
  have h2 : (452.647164379 : ℝ) + ((3099 : ℝ) - 3079) * (0.124496426388 : ℝ) ≤ (455.137092907 : ℝ) := by
    norm_num
  linarith

/-- `455.068247116 ≤ li 3099`, carried from `452.580324691 ≤ li 3079`. -/
private lemma Lb_22 : (455.068247104 : ℝ) ≤ liPV (3099 : ℝ) := by
  have hh := (lg_3099).2
  have hgl := (lg_3099).1
  have hpos : (0 : ℝ) < log (3099 : ℝ) := by linarith
  have hs : (0.124396121235 : ℝ) ≤ 1 / log (3099 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (3079 : ℝ)) (b := (3099 : ℝ)) (C := (452.580324680 : ℝ))
    (s := (0.124396121235 : ℝ)) (by norm_num) (by norm_num) Lb_21 hs (3099 : ℝ) (by norm_num) (by norm_num)
  have h2 : (452.580324680 : ℝ) + ((3099 : ℝ) - 3079) * (0.124396121235 : ℝ) ≥ (455.068247104 : ℝ) := by
    norm_num
  linarith
/-- `li 3119 ≤ 457.625016060`, carried from `li 3099 ≤ 455.137092899`. -/
private lemma Cb_23 : liPV (3119 : ℝ) ≤ (457.625016068 : ℝ) := by
  have hl := (lg_3099).1
  have hpos : (0 : ℝ) < log (3099 : ℝ) := by linarith
  have hs : 1 / log (3099 : ℝ) ≤ (0.124396158025 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (3099 : ℝ)) (C := (455.137092907 : ℝ)) (s := (0.124396158025 : ℝ))
    (by norm_num) Cb_22 hs (3119 : ℝ) (by norm_num)
  have h2 : (455.137092907 : ℝ) + ((3119 : ℝ) - 3099) * (0.124396158025 : ℝ) ≤ (457.625016068 : ℝ) := by
    norm_num
  linarith

/-- `457.554180147 ≤ li 3119`, carried from `455.068247116 ≤ li 3099`. -/
private lemma Lb_23 : (457.554180135 : ℝ) ≤ liPV (3119 : ℝ) := by
  have hh := (lg_3119).2
  have hgl := (lg_3119).1
  have hpos : (0 : ℝ) < log (3119 : ℝ) := by linarith
  have hs : (0.124296651580 : ℝ) ≤ 1 / log (3119 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (3099 : ℝ)) (b := (3119 : ℝ)) (C := (455.068247104 : ℝ))
    (s := (0.124296651580 : ℝ)) (by norm_num) (by norm_num) Lb_22 hs (3119 : ℝ) (by norm_num) (by norm_num)
  have h2 : (455.068247104 : ℝ) + ((3119 : ℝ) - 3099) * (0.124296651580 : ℝ) ≥ (457.554180135 : ℝ) := by
    norm_num
  linarith
/-- `li 3139 ≤ 460.110949960`, carried from `li 3119 ≤ 457.625016060`. -/
private lemma Cb_24 : liPV (3139 : ℝ) ≤ (460.110949969 : ℝ) := by
  have hl := (lg_3119).1
  have hpos : (0 : ℝ) < log (3119 : ℝ) := by linarith
  have hs : 1 / log (3119 : ℝ) ≤ (0.124296695019 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have h := li_up_block (a := (3119 : ℝ)) (C := (457.625016068 : ℝ)) (s := (0.124296695019 : ℝ))
    (by norm_num) Cb_23 hs (3139 : ℝ) (by norm_num)
  have h2 : (457.625016068 : ℝ) + ((3139 : ℝ) - 3119) * (0.124296695019 : ℝ) ≤ (460.110949969 : ℝ) := by
    norm_num
  linarith

/-- `460.038139640 ≤ li 3139`, carried from `457.554180147 ≤ li 3119`. -/
private lemma Lb_24 : (460.038139628 : ℝ) ≤ liPV (3139 : ℝ) := by
  have hh := (lg_3139).2
  have hgl := (lg_3139).1
  have hpos : (0 : ℝ) < log (3139 : ℝ) := by linarith
  have hs : (0.124197974658 : ℝ) ≤ 1 / log (3139 : ℝ) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have h := li_lo_block (a := (3119 : ℝ)) (b := (3139 : ℝ)) (C := (457.554180135 : ℝ))
    (s := (0.124197974658 : ℝ)) (by norm_num) (by norm_num) Lb_23 hs (3139 : ℝ) (by norm_num) (by norm_num)
  have h2 : (457.554180135 : ℝ) + ((3139 : ℝ) - 3119) * (0.124197974658 : ℝ) ≥ (460.038139628 : ℝ) := by
    norm_num
  linarith


/-- The degree-32 series at the endpoints of `log 3159`. -/
private lemma s32_8lo : (459.8901914 : ℝ) ≤
    ∑ k ∈ Finset.range 32, (8.0580107996 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma s32_8hi :
    ∑ k ∈ Finset.range 32, (8.0580108017 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) ≤
      (459.8901923 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The degree-32 series at `log 2`. -/
private lemma s32_2lo : (0.8344610 : ℝ) ≤
    ∑ k ∈ Finset.range 32, (0.6931471803 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma s32_2hi :
    ∑ k ∈ Finset.range 32, (0.6931471806 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) ≤
      (0.8344611 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The piece error `(3159 - 2) * (2 * 8.07^32 / (33! * 2))` on `[2, 3159]` is below `10⁻⁴`. -/
private lemma piece_error_32 :
    ((3159 : ℝ) - 2) * (2 * (8.07 : ℝ) ^ 32 / (((32 + 1).factorial : ℝ) * 2)) ≤ 0.00004 := by
  norm_num [Nat.factorial]
/-- `log (log 3159)` to `10⁻⁷`, from `4 log 2 - log (1 - x)` at the endpoints of `log 3159`. -/
private lemma ll_3159 : (2.0866666 : ℝ) ≤ log (log (3159 : ℝ)) ∧
    log (log (3159 : ℝ)) ≤ 2.0866668 := by
  obtain ⟨hb1, hb2⟩ := lg_3159
  obtain ⟨ha1, ha2⟩ := log_two_encl
  have hp0 : (0 : ℝ) < 8.0580107996 := by norm_num
  have hp3 : (0 : ℝ) < log (3159 : ℝ) := by linarith
  have e0 : log 8.0580107996 = 4 * log 2 + log (1 - 0.496374325025) := by
    rw [show (8.0580107996 : ℝ) = 16 * (1 - 0.496374325025) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have e1 : log 8.0580108017 = 4 * log 2 + log (1 - 0.49637432489375) := by
    rw [show (8.0580108017 : ℝ) = 16 * (1 - 0.49637432489375) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hn1, hn2⟩ := neglog_one_sub (x := 0.496374325025) (by norm_num) (by norm_num) 24
  obtain ⟨hn3, hn4⟩ := neglog_one_sub (x := 0.49637432489375) (by norm_num) (by norm_num) 24
  have hs2 : (∑ i ∈ Finset.range 24, (0.496374325025 : ℝ) ^ (i + 1) / (i + 1)) +
      (0.496374325025 : ℝ) ^ (24 + 1) / (1 - 0.496374325025) ≤ 0.68592205 := by
    norm_num [Finset.sum_range_succ]
  have hs3 : (0.68592194 : ℝ) ≤
      (∑ i ∈ Finset.range 24, (0.49637432489375 : ℝ) ^ (i + 1) / (i + 1)) -
        (0.49637432489375 : ℝ) ^ (24 + 1) / (1 - 0.49637432489375) := by
    norm_num [Finset.sum_range_succ]
  constructor
  · have h := Real.log_le_log hp0 hb1
    rw [e0] at h
    linarith
  · have h := Real.log_le_log hp3 hb2
    rw [e1] at h
    linarith

/-- `li 3159 ≤ 462.555011100`: `li 2 ≤ 1.046` plus the piece estimate on `[2, 3159]` at `N = 32`. -/
private lemma Cb_25 : liPV (3159 : ℝ) ≤ (462.555011200 : ℝ) := by
  have h2lo := liPV_two_ge
  have h2hi := h2lo
  have h2hi' := LiTwo.liPV_two_le_1046
  obtain ⟨hm1, hm2⟩ := loglog_2_encl
  obtain ⟨hl1, hl2⟩ := ll_3159
  have hp3 : (0 : ℝ) < log (3159 : ℝ) := by linarith [(lg_3159).1]
  rw [liPV_eq_add (by norm_num : (2 : ℝ) ≤ 3159)]
  set Sb := ∑ k ∈ Finset.range 32,
    (log (3159 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSb
  set Sa := ∑ k ∈ Finset.range 32, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSa
  set I : ℝ := ∫ t in (2 : ℝ)..3159, 1 / log t with hI
  have hSb1 := liS_mono 32 (x := (8.0580107996 : ℝ)) (y := log (3159 : ℝ)) (by norm_num)
    (lg_3159).1
  have hSb2 := liS_mono 32 (x := log (3159 : ℝ)) (y := (8.0580108017 : ℝ)) hp3.le
    (lg_3159).2
  have hSa1 := liS_mono 32 (x := (0.6931471803 : ℝ)) (y := log 2) (by norm_num)
    (by linarith [(log_two_encl).1])
  have hSa2 := liS_mono 32 (x := log 2) (y := (0.6931471806 : ℝ))
    (by linarith [(log_two_encl).1]) (log_two_encl).2
  have hSbl : (459.8901914 : ℝ) ≤ Sb := le_trans s32_8lo hSb1
  have hSbh : Sb ≤ (459.8901923 : ℝ) := le_trans hSb2 s32_8hi
  have hSal : (0.8344610 : ℝ) ≤ Sa := le_trans s32_2lo hSa1
  have hSah : Sa ≤ (0.8344611 : ℝ) := le_trans hSa2 s32_2hi
  have hU : log (3159 : ℝ) ≤ 8.07 := by linarith [(lg_3159).2]
  have hUN : (8.07 : ℝ) / (((32 + 1 : ℕ).succ : ℕ) : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨hp1, hp2⟩ := li_piece_S114p 32 (a := (2 : ℝ)) (b := 3159) (U := 8.07)
    (by norm_num) (by norm_num) hU hUN
  have hp1' : log (log (3159 : ℝ)) + Sb - (log (log 2) + Sa) ≤ I := by
    rw [hSb, hSa]
    exact hp1
  have hp2' : I ≤ log (log (3159 : ℝ)) + Sb - (log (log 2) + Sa) +
      (((3159 : ℝ) - 2) * (2 * (8.07 : ℝ) ^ 32 / (((32 + 1).factorial : ℝ) * 2))) := by
    rw [hSb, hSa]
    exact hp2
  have hGl : (461.50890980 : ℝ) ≤ log (log (3159 : ℝ)) + Sb - (log (log 2) + Sa) := by
    linarith
  have hGu : log (log (3159 : ℝ)) + Sb - (log (log 2) + Sa) +
      (((3159 : ℝ) - 2) * (2 * (8.07 : ℝ) ^ 32 / (((32 + 1).factorial : ℝ) * 2))) ≤
      (461.508960 : ℝ) := by
    linarith [piece_error_32]
  linarith


/-- `462.553909800 ≤ li 3159`: `li 2 ≥ 1.045` plus the piece estimate on `[2, 3159]`. -/
private lemma Lb_25 : (462.553909800 : ℝ) ≤ liPV (3159 : ℝ) := by
  have h2lo := liPV_two_ge
  have h2hi := h2lo
  have h2hi' := LiTwo.liPV_two_le_1046
  obtain ⟨hm1, hm2⟩ := loglog_2_encl
  obtain ⟨hl1, hl2⟩ := ll_3159
  have hp3 : (0 : ℝ) < log (3159 : ℝ) := by linarith [(lg_3159).1]
  rw [liPV_eq_add (by norm_num : (2 : ℝ) ≤ 3159)]
  set Sb := ∑ k ∈ Finset.range 32,
    (log (3159 : ℝ)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSb
  set Sa := ∑ k ∈ Finset.range 32, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSa
  set I : ℝ := ∫ t in (2 : ℝ)..3159, 1 / log t with hI
  have hSb1 := liS_mono 32 (x := (8.0580107996 : ℝ)) (y := log (3159 : ℝ)) (by norm_num)
    (lg_3159).1
  have hSb2 := liS_mono 32 (x := log (3159 : ℝ)) (y := (8.0580108017 : ℝ)) hp3.le
    (lg_3159).2
  have hSa1 := liS_mono 32 (x := (0.6931471803 : ℝ)) (y := log 2) (by norm_num)
    (by linarith [(log_two_encl).1])
  have hSa2 := liS_mono 32 (x := log 2) (y := (0.6931471806 : ℝ))
    (by linarith [(log_two_encl).1]) (log_two_encl).2
  have hSbl : (459.8901914 : ℝ) ≤ Sb := le_trans s32_8lo hSb1
  have hSbh : Sb ≤ (459.8901923 : ℝ) := le_trans hSb2 s32_8hi
  have hSal : (0.8344610 : ℝ) ≤ Sa := le_trans s32_2lo hSa1
  have hSah : Sa ≤ (0.8344611 : ℝ) := le_trans hSa2 s32_2hi
  have hU : log (3159 : ℝ) ≤ 8.07 := by linarith [(lg_3159).2]
  have hUN : (8.07 : ℝ) / (((32 + 1 : ℕ).succ : ℕ) : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨hp1, hp2⟩ := li_piece_S114p 32 (a := (2 : ℝ)) (b := 3159) (U := 8.07)
    (by norm_num) (by norm_num) hU hUN
  have hp1' : log (log (3159 : ℝ)) + Sb - (log (log 2) + Sa) ≤ I := by
    rw [hSb, hSa]
    exact hp1
  have hp2' : I ≤ log (log (3159 : ℝ)) + Sb - (log (log 2) + Sa) +
      (((3159 : ℝ) - 2) * (2 * (8.07 : ℝ) ^ 32 / (((32 + 1).factorial : ℝ) * 2))) := by
    rw [hSb, hSa]
    exact hp2
  have hGlo : (461.508909800 : ℝ) ≤ log (log (3159 : ℝ)) + Sb - (log (log 2) + Sa) := by
    linarith
  linarith

/-- The table on `[2659, 2679)`. -/
private lemma hs_0 : 1 / log (2659 : ℝ) ≤ (0.126811737249 : ℝ) := by
  have hl := (lg_2659).1
  have hpos : (0 : ℝ) < log (2659 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_0 : ∀ n : ℕ, 2659 ≤ n → n < 2679 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2659 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2659 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2678 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2678))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_0
    have hpc := pcA_2678
    linarith
  have hF := F_block (a := (2659 : ℝ)) (F := (0.1529260187 : ℝ)) (by linarith [exp_two_le']) Ff_2659 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2659 : ℝ)) (C := (399.864130000 : ℝ)) (s := (0.126811737249 : ℝ))
    (by norm_num) Cb_0 hs_0
  rcases Nat.lt_or_ge n 2663 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (385 : ℝ) :=
      pc_const (p := 2659) (q := 2663) (k := 385) pcA_2659 pcA_2662 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (400.371376949 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2659) * (0.126811737249 : ℝ) ≤ ((2663 : ℝ) - 2659) * (0.126811737249 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2663 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126811737249 : ℝ) by norm_num]
      have hCq : (399.864130000 : ℝ) + ((2663 : ℝ) - 2659) * (0.126811737249 : ℝ) ≤ (400.371376949 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (400.371376949 : ℝ) - (385 : ℝ) := by norm_num
    have hchk : ((400.371376949 : ℝ) - (385 : ℝ)) * (0.1529260187 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((400.371376949 : ℝ) - (385 : ℝ)) * (0.1529260187 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2671 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (386 : ℝ) :=
      pc_const (p := 2663) (q := 2671) (k := 386) pcA_2663 pcA_2670 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (401.385870847 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2659) * (0.126811737249 : ℝ) ≤ ((2671 : ℝ) - 2659) * (0.126811737249 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2671 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126811737249 : ℝ) by norm_num]
      have hCq : (399.864130000 : ℝ) + ((2671 : ℝ) - 2659) * (0.126811737249 : ℝ) ≤ (401.385870847 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (401.385870847 : ℝ) - (386 : ℝ) := by norm_num
    have hchk : ((401.385870847 : ℝ) - (386 : ℝ)) * (0.1529260187 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((401.385870847 : ℝ) - (386 : ℝ)) * (0.1529260187 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2677 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (387 : ℝ) :=
      pc_const (p := 2671) (q := 2677) (k := 387) pcA_2671 pcA_2676 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (402.146741271 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2659) * (0.126811737249 : ℝ) ≤ ((2677 : ℝ) - 2659) * (0.126811737249 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2677 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126811737249 : ℝ) by norm_num]
      have hCq : (399.864130000 : ℝ) + ((2677 : ℝ) - 2659) * (0.126811737249 : ℝ) ≤ (402.146741271 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (402.146741271 : ℝ) - (387 : ℝ) := by norm_num
    have hchk : ((402.146741271 : ℝ) - (387 : ℝ)) * (0.1529260187 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((402.146741271 : ℝ) - (387 : ℝ)) * (0.1529260187 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (388 : ℝ) :=
      pc_const (p := 2677) (q := 2679) (k := 388) pcA_2677 pcA_2678 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (402.400364745 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2659) * (0.126811737249 : ℝ) ≤ ((2679 : ℝ) - 2659) * (0.126811737249 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2679 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126811737249 : ℝ) by norm_num]
      have hCq : (399.864130000 : ℝ) + ((2679 : ℝ) - 2659) * (0.126811737249 : ℝ) ≤ (402.400364745 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (402.400364745 : ℝ) - (388 : ℝ) := by norm_num
    have hchk : ((402.400364745 : ℝ) - (388 : ℝ)) * (0.1529260187 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((402.400364745 : ℝ) - (388 : ℝ)) * (0.1529260187 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2679, 2699)`. -/
private lemma hs_1 : 1 / log (2679 : ℝ) ≤ (0.126691347557 : ℝ) := by
  have hl := (lg_2679).1
  have hpos : (0 : ℝ) < log (2679 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_1 : ∀ n : ℕ, 2679 ≤ n → n < 2699 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2679 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2679 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2698 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2698))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_1
    have hpc := pcA_2698
    linarith
  have hF := F_block (a := (2679 : ℝ)) (F := (0.1524988927 : ℝ)) (by linarith [exp_two_le']) Ff_2679 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2679 : ℝ)) (C := (402.400364745 : ℝ)) (s := (0.126691347557 : ℝ))
    (by norm_num) Cb_1 hs_1
  rcases Nat.lt_or_ge n 2683 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (388 : ℝ) :=
      pc_const (p := 2679) (q := 2683) (k := 388) pcA_2679 pcA_2682 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (402.907130136 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2679) * (0.126691347557 : ℝ) ≤ ((2683 : ℝ) - 2679) * (0.126691347557 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2683 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126691347557 : ℝ) by norm_num]
      have hCq : (402.400364745 : ℝ) + ((2683 : ℝ) - 2679) * (0.126691347557 : ℝ) ≤ (402.907130136 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (402.907130136 : ℝ) - (388 : ℝ) := by norm_num
    have hchk : ((402.907130136 : ℝ) - (388 : ℝ)) * (0.1524988927 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((402.907130136 : ℝ) - (388 : ℝ)) * (0.1524988927 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2687 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (389 : ℝ) :=
      pc_const (p := 2683) (q := 2687) (k := 389) pcA_2683 pcA_2686 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (403.413895526 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2679) * (0.126691347557 : ℝ) ≤ ((2687 : ℝ) - 2679) * (0.126691347557 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2687 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126691347557 : ℝ) by norm_num]
      have hCq : (402.400364745 : ℝ) + ((2687 : ℝ) - 2679) * (0.126691347557 : ℝ) ≤ (403.413895526 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (403.413895526 : ℝ) - (389 : ℝ) := by norm_num
    have hchk : ((403.413895526 : ℝ) - (389 : ℝ)) * (0.1524988927 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((403.413895526 : ℝ) - (389 : ℝ)) * (0.1524988927 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2689 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (390 : ℝ) :=
      pc_const (p := 2687) (q := 2689) (k := 390) pcA_2687 pcA_2688 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (403.667278221 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2679) * (0.126691347557 : ℝ) ≤ ((2689 : ℝ) - 2679) * (0.126691347557 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2689 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126691347557 : ℝ) by norm_num]
      have hCq : (402.400364745 : ℝ) + ((2689 : ℝ) - 2679) * (0.126691347557 : ℝ) ≤ (403.667278221 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (403.667278221 : ℝ) - (390 : ℝ) := by norm_num
    have hchk : ((403.667278221 : ℝ) - (390 : ℝ)) * (0.1524988927 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((403.667278221 : ℝ) - (390 : ℝ)) * (0.1524988927 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2693 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (391 : ℝ) :=
      pc_const (p := 2689) (q := 2693) (k := 391) pcA_2689 pcA_2692 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (404.174043611 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2679) * (0.126691347557 : ℝ) ≤ ((2693 : ℝ) - 2679) * (0.126691347557 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2693 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126691347557 : ℝ) by norm_num]
      have hCq : (402.400364745 : ℝ) + ((2693 : ℝ) - 2679) * (0.126691347557 : ℝ) ≤ (404.174043611 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (404.174043611 : ℝ) - (391 : ℝ) := by norm_num
    have hchk : ((404.174043611 : ℝ) - (391 : ℝ)) * (0.1524988927 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((404.174043611 : ℝ) - (391 : ℝ)) * (0.1524988927 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (392 : ℝ) :=
      pc_const (p := 2693) (q := 2699) (k := 392) pcA_2693 pcA_2698 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (404.934191697 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2679) * (0.126691347557 : ℝ) ≤ ((2699 : ℝ) - 2679) * (0.126691347557 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2699 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126691347557 : ℝ) by norm_num]
      have hCq : (402.400364745 : ℝ) + ((2699 : ℝ) - 2679) * (0.126691347557 : ℝ) ≤ (404.934191697 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (404.934191697 : ℝ) - (392 : ℝ) := by norm_num
    have hchk : ((404.934191697 : ℝ) - (392 : ℝ)) * (0.1524988927 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((404.934191697 : ℝ) - (392 : ℝ)) * (0.1524988927 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2699, 2719)`. -/
private lemma hs_2 : 1 / log (2699 : ℝ) ≤ (0.126572079029 : ℝ) := by
  have hl := (lg_2699).1
  have hpos : (0 : ℝ) < log (2699 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_2 : ∀ n : ℕ, 2699 ≤ n → n < 2719 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2699 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2699 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2718 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2718))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_2
    have hpc := pcA_2718
    linarith
  have hF := F_block (a := (2699 : ℝ)) (F := (0.1520759901 : ℝ)) (by linarith [exp_two_le']) Ff_2699 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2699 : ℝ)) (C := (404.934191697 : ℝ)) (s := (0.126572079029 : ℝ))
    (by norm_num) Cb_2 hs_2
  rcases Nat.lt_or_ge n 2707 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (393 : ℝ) :=
      pc_const (p := 2699) (q := 2707) (k := 393) pcA_2699 pcA_2706 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (405.946768330 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2699) * (0.126572079029 : ℝ) ≤ ((2707 : ℝ) - 2699) * (0.126572079029 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2707 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126572079029 : ℝ) by norm_num]
      have hCq : (404.934191697 : ℝ) + ((2707 : ℝ) - 2699) * (0.126572079029 : ℝ) ≤ (405.946768330 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (405.946768330 : ℝ) - (393 : ℝ) := by norm_num
    have hchk : ((405.946768330 : ℝ) - (393 : ℝ)) * (0.1520759901 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((405.946768330 : ℝ) - (393 : ℝ)) * (0.1520759901 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2711 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (394 : ℝ) :=
      pc_const (p := 2707) (q := 2711) (k := 394) pcA_2707 pcA_2710 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (406.453056646 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2699) * (0.126572079029 : ℝ) ≤ ((2711 : ℝ) - 2699) * (0.126572079029 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2711 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126572079029 : ℝ) by norm_num]
      have hCq : (404.934191697 : ℝ) + ((2711 : ℝ) - 2699) * (0.126572079029 : ℝ) ≤ (406.453056646 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (406.453056646 : ℝ) - (394 : ℝ) := by norm_num
    have hchk : ((406.453056646 : ℝ) - (394 : ℝ)) * (0.1520759901 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((406.453056646 : ℝ) - (394 : ℝ)) * (0.1520759901 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2713 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (395 : ℝ) :=
      pc_const (p := 2711) (q := 2713) (k := 395) pcA_2711 pcA_2712 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (406.706200804 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2699) * (0.126572079029 : ℝ) ≤ ((2713 : ℝ) - 2699) * (0.126572079029 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2713 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126572079029 : ℝ) by norm_num]
      have hCq : (404.934191697 : ℝ) + ((2713 : ℝ) - 2699) * (0.126572079029 : ℝ) ≤ (406.706200804 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (406.706200804 : ℝ) - (395 : ℝ) := by norm_num
    have hchk : ((406.706200804 : ℝ) - (395 : ℝ)) * (0.1520759901 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((406.706200804 : ℝ) - (395 : ℝ)) * (0.1520759901 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (396 : ℝ) :=
      pc_const (p := 2713) (q := 2719) (k := 396) pcA_2713 pcA_2718 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (407.465633278 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2699) * (0.126572079029 : ℝ) ≤ ((2719 : ℝ) - 2699) * (0.126572079029 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2719 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126572079029 : ℝ) by norm_num]
      have hCq : (404.934191697 : ℝ) + ((2719 : ℝ) - 2699) * (0.126572079029 : ℝ) ≤ (407.465633278 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (407.465633278 : ℝ) - (396 : ℝ) := by norm_num
    have hchk : ((407.465633278 : ℝ) - (396 : ℝ)) * (0.1520759901 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((407.465633278 : ℝ) - (396 : ℝ)) * (0.1520759901 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2719, 2739)`. -/
private lemma hs_3 : 1 / log (2719 : ℝ) ≤ (0.126453912939 : ℝ) := by
  have hl := (lg_2719).1
  have hpos : (0 : ℝ) < log (2719 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_3 : ∀ n : ℕ, 2719 ≤ n → n < 2739 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2719 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2719 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2738 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2738))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_3
    have hpc := pcA_2738
    linarith
  have hF := F_block (a := (2719 : ℝ)) (F := (0.1516572331 : ℝ)) (by linarith [exp_two_le']) Ff_2719 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2719 : ℝ)) (C := (407.465633278 : ℝ)) (s := (0.126453912939 : ℝ))
    (by norm_num) Cb_3 hs_3
  rcases Nat.lt_or_ge n 2729 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (397 : ℝ) :=
      pc_const (p := 2719) (q := 2729) (k := 397) pcA_2719 pcA_2728 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (408.730172408 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2719) * (0.126453912939 : ℝ) ≤ ((2729 : ℝ) - 2719) * (0.126453912939 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2729 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126453912939 : ℝ) by norm_num]
      have hCq : (407.465633278 : ℝ) + ((2729 : ℝ) - 2719) * (0.126453912939 : ℝ) ≤ (408.730172408 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (408.730172408 : ℝ) - (397 : ℝ) := by norm_num
    have hchk : ((408.730172408 : ℝ) - (397 : ℝ)) * (0.1516572331 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((408.730172408 : ℝ) - (397 : ℝ)) * (0.1516572331 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2731 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (398 : ℝ) :=
      pc_const (p := 2729) (q := 2731) (k := 398) pcA_2729 pcA_2730 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (408.983080234 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2719) * (0.126453912939 : ℝ) ≤ ((2731 : ℝ) - 2719) * (0.126453912939 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2731 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126453912939 : ℝ) by norm_num]
      have hCq : (407.465633278 : ℝ) + ((2731 : ℝ) - 2719) * (0.126453912939 : ℝ) ≤ (408.983080234 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (408.983080234 : ℝ) - (398 : ℝ) := by norm_num
    have hchk : ((408.983080234 : ℝ) - (398 : ℝ)) * (0.1516572331 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((408.983080234 : ℝ) - (398 : ℝ)) * (0.1516572331 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (399 : ℝ) :=
      pc_const (p := 2731) (q := 2739) (k := 399) pcA_2731 pcA_2738 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (409.994711537 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2719) * (0.126453912939 : ℝ) ≤ ((2739 : ℝ) - 2719) * (0.126453912939 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2739 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126453912939 : ℝ) by norm_num]
      have hCq : (407.465633278 : ℝ) + ((2739 : ℝ) - 2719) * (0.126453912939 : ℝ) ≤ (409.994711537 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (409.994711537 : ℝ) - (399 : ℝ) := by norm_num
    have hchk : ((409.994711537 : ℝ) - (399 : ℝ)) * (0.1516572331 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((409.994711537 : ℝ) - (399 : ℝ)) * (0.1516572331 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2739, 2759)`. -/
private lemma hs_4 : 1 / log (2739 : ℝ) ≤ (0.126336830896 : ℝ) := by
  have hl := (lg_2739).1
  have hpos : (0 : ℝ) < log (2739 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_4 : ∀ n : ℕ, 2739 ≤ n → n < 2759 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2739 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2739 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2758 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2758))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_4
    have hpc := pcA_2758
    linarith
  have hF := F_block (a := (2739 : ℝ)) (F := (0.1512425571 : ℝ)) (by linarith [exp_two_le']) Ff_2739 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2739 : ℝ)) (C := (409.994711537 : ℝ)) (s := (0.126336830896 : ℝ))
    (by norm_num) Cb_4 hs_4
  rcases Nat.lt_or_ge n 2741 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (399 : ℝ) :=
      pc_const (p := 2739) (q := 2741) (k := 399) pcA_2739 pcA_2740 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (410.247385199 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2739) * (0.126336830896 : ℝ) ≤ ((2741 : ℝ) - 2739) * (0.126336830896 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2741 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126336830896 : ℝ) by norm_num]
      have hCq : (409.994711537 : ℝ) + ((2741 : ℝ) - 2739) * (0.126336830896 : ℝ) ≤ (410.247385199 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (410.247385199 : ℝ) - (399 : ℝ) := by norm_num
    have hchk : ((410.247385199 : ℝ) - (399 : ℝ)) * (0.1512425571 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((410.247385199 : ℝ) - (399 : ℝ)) * (0.1512425571 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2749 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (400 : ℝ) :=
      pc_const (p := 2741) (q := 2749) (k := 400) pcA_2741 pcA_2748 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (411.258079846 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2739) * (0.126336830896 : ℝ) ≤ ((2749 : ℝ) - 2739) * (0.126336830896 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2749 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126336830896 : ℝ) by norm_num]
      have hCq : (409.994711537 : ℝ) + ((2749 : ℝ) - 2739) * (0.126336830896 : ℝ) ≤ (411.258079846 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (411.258079846 : ℝ) - (400 : ℝ) := by norm_num
    have hchk : ((411.258079846 : ℝ) - (400 : ℝ)) * (0.1512425571 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((411.258079846 : ℝ) - (400 : ℝ)) * (0.1512425571 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2753 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (401 : ℝ) :=
      pc_const (p := 2749) (q := 2753) (k := 401) pcA_2749 pcA_2752 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (411.763427170 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2739) * (0.126336830896 : ℝ) ≤ ((2753 : ℝ) - 2739) * (0.126336830896 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2753 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126336830896 : ℝ) by norm_num]
      have hCq : (409.994711537 : ℝ) + ((2753 : ℝ) - 2739) * (0.126336830896 : ℝ) ≤ (411.763427170 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (411.763427170 : ℝ) - (401 : ℝ) := by norm_num
    have hchk : ((411.763427170 : ℝ) - (401 : ℝ)) * (0.1512425571 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((411.763427170 : ℝ) - (401 : ℝ)) * (0.1512425571 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (402 : ℝ) :=
      pc_const (p := 2753) (q := 2759) (k := 402) pcA_2753 pcA_2758 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (412.521448155 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2739) * (0.126336830896 : ℝ) ≤ ((2759 : ℝ) - 2739) * (0.126336830896 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2759 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126336830896 : ℝ) by norm_num]
      have hCq : (409.994711537 : ℝ) + ((2759 : ℝ) - 2739) * (0.126336830896 : ℝ) ≤ (412.521448155 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (412.521448155 : ℝ) - (402 : ℝ) := by norm_num
    have hchk : ((412.521448155 : ℝ) - (402 : ℝ)) * (0.1512425571 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((412.521448155 : ℝ) - (402 : ℝ)) * (0.1512425571 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2759, 2779)`. -/
private lemma hs_5 : 1 / log (2759 : ℝ) ≤ (0.126220814957 : ℝ) := by
  have hl := (lg_2759).1
  have hpos : (0 : ℝ) < log (2759 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_5 : ∀ n : ℕ, 2759 ≤ n → n < 2779 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2759 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2759 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2778 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2778))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_5
    have hpc := pcA_2778
    linarith
  have hF := F_block (a := (2759 : ℝ)) (F := (0.1508318928 : ℝ)) (by linarith [exp_two_le']) Ff_2759 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2759 : ℝ)) (C := (412.521448155 : ℝ)) (s := (0.126220814957 : ℝ))
    (by norm_num) Cb_5 hs_5
  rcases Nat.lt_or_ge n 2767 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (402 : ℝ) :=
      pc_const (p := 2759) (q := 2767) (k := 402) pcA_2759 pcA_2766 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (413.531214675 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2759) * (0.126220814957 : ℝ) ≤ ((2767 : ℝ) - 2759) * (0.126220814957 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2767 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126220814957 : ℝ) by norm_num]
      have hCq : (412.521448155 : ℝ) + ((2767 : ℝ) - 2759) * (0.126220814957 : ℝ) ≤ (413.531214675 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (413.531214675 : ℝ) - (402 : ℝ) := by norm_num
    have hchk : ((413.531214675 : ℝ) - (402 : ℝ)) * (0.1508318928 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((413.531214675 : ℝ) - (402 : ℝ)) * (0.1508318928 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2777 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (403 : ℝ) :=
      pc_const (p := 2767) (q := 2777) (k := 403) pcA_2767 pcA_2776 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (414.793422825 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2759) * (0.126220814957 : ℝ) ≤ ((2777 : ℝ) - 2759) * (0.126220814957 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2777 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126220814957 : ℝ) by norm_num]
      have hCq : (412.521448155 : ℝ) + ((2777 : ℝ) - 2759) * (0.126220814957 : ℝ) ≤ (414.793422825 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (414.793422825 : ℝ) - (403 : ℝ) := by norm_num
    have hchk : ((414.793422825 : ℝ) - (403 : ℝ)) * (0.1508318928 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((414.793422825 : ℝ) - (403 : ℝ)) * (0.1508318928 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (404 : ℝ) :=
      pc_const (p := 2777) (q := 2779) (k := 404) pcA_2777 pcA_2778 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (415.045864455 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2759) * (0.126220814957 : ℝ) ≤ ((2779 : ℝ) - 2759) * (0.126220814957 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2779 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126220814957 : ℝ) by norm_num]
      have hCq : (412.521448155 : ℝ) + ((2779 : ℝ) - 2759) * (0.126220814957 : ℝ) ≤ (415.045864455 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (415.045864455 : ℝ) - (404 : ℝ) := by norm_num
    have hchk : ((415.045864455 : ℝ) - (404 : ℝ)) * (0.1508318928 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((415.045864455 : ℝ) - (404 : ℝ)) * (0.1508318928 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2779, 2799)`. -/
private lemma hs_6 : 1 / log (2779 : ℝ) ≤ (0.126105847606 : ℝ) := by
  have hl := (lg_2779).1
  have hpos : (0 : ℝ) < log (2779 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_6 : ∀ n : ℕ, 2779 ≤ n → n < 2799 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2779 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2779 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2798 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2798))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_6
    have hpc := pcA_2798
    linarith
  have hF := F_block (a := (2779 : ℝ)) (F := (0.1504251693 : ℝ)) (by linarith [exp_two_le']) Ff_2779 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2779 : ℝ)) (C := (415.045864455 : ℝ)) (s := (0.126105847606 : ℝ))
    (by norm_num) Cb_6 hs_6
  rcases Nat.lt_or_ge n 2789 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (404 : ℝ) :=
      pc_const (p := 2779) (q := 2789) (k := 404) pcA_2779 pcA_2788 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (416.306922932 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2779) * (0.126105847606 : ℝ) ≤ ((2789 : ℝ) - 2779) * (0.126105847606 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2789 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126105847606 : ℝ) by norm_num]
      have hCq : (415.045864455 : ℝ) + ((2789 : ℝ) - 2779) * (0.126105847606 : ℝ) ≤ (416.306922932 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (416.306922932 : ℝ) - (404 : ℝ) := by norm_num
    have hchk : ((416.306922932 : ℝ) - (404 : ℝ)) * (0.1504251693 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((416.306922932 : ℝ) - (404 : ℝ)) * (0.1504251693 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2791 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (405 : ℝ) :=
      pc_const (p := 2789) (q := 2791) (k := 405) pcA_2789 pcA_2790 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (416.559134627 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2779) * (0.126105847606 : ℝ) ≤ ((2791 : ℝ) - 2779) * (0.126105847606 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2791 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126105847606 : ℝ) by norm_num]
      have hCq : (415.045864455 : ℝ) + ((2791 : ℝ) - 2779) * (0.126105847606 : ℝ) ≤ (416.559134627 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (416.559134627 : ℝ) - (405 : ℝ) := by norm_num
    have hchk : ((416.559134627 : ℝ) - (405 : ℝ)) * (0.1504251693 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((416.559134627 : ℝ) - (405 : ℝ)) * (0.1504251693 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2797 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (406 : ℝ) :=
      pc_const (p := 2791) (q := 2797) (k := 406) pcA_2791 pcA_2796 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (417.315769712 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2779) * (0.126105847606 : ℝ) ≤ ((2797 : ℝ) - 2779) * (0.126105847606 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2797 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126105847606 : ℝ) by norm_num]
      have hCq : (415.045864455 : ℝ) + ((2797 : ℝ) - 2779) * (0.126105847606 : ℝ) ≤ (417.315769712 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (417.315769712 : ℝ) - (406 : ℝ) := by norm_num
    have hchk : ((417.315769712 : ℝ) - (406 : ℝ)) * (0.1504251693 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((417.315769712 : ℝ) - (406 : ℝ)) * (0.1504251693 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (407 : ℝ) :=
      pc_const (p := 2797) (q := 2799) (k := 407) pcA_2797 pcA_2798 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (417.567981408 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2779) * (0.126105847606 : ℝ) ≤ ((2799 : ℝ) - 2779) * (0.126105847606 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2799 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.126105847606 : ℝ) by norm_num]
      have hCq : (415.045864455 : ℝ) + ((2799 : ℝ) - 2779) * (0.126105847606 : ℝ) ≤ (417.567981408 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (417.567981408 : ℝ) - (407 : ℝ) := by norm_num
    have hchk : ((417.567981408 : ℝ) - (407 : ℝ)) * (0.1504251693 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((417.567981408 : ℝ) - (407 : ℝ)) * (0.1504251693 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2799, 2819)`. -/
private lemma hs_7 : 1 / log (2799 : ℝ) ≤ (0.125991911739 : ℝ) := by
  have hl := (lg_2799).1
  have hpos : (0 : ℝ) < log (2799 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_7 : ∀ n : ℕ, 2799 ≤ n → n < 2819 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2799 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2799 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2818 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2818))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_7
    have hpc := pcA_2818
    linarith
  have hF := F_block (a := (2799 : ℝ)) (F := (0.1500223254 : ℝ)) (by linarith [exp_two_le']) Ff_2799 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2799 : ℝ)) (C := (417.567981408 : ℝ)) (s := (0.125991911739 : ℝ))
    (by norm_num) Cb_7 hs_7
  rcases Nat.lt_or_ge n 2801 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (407 : ℝ) :=
      pc_const (p := 2799) (q := 2801) (k := 407) pcA_2799 pcA_2800 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (417.819965232 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2799) * (0.125991911739 : ℝ) ≤ ((2801 : ℝ) - 2799) * (0.125991911739 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2801 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125991911739 : ℝ) by norm_num]
      have hCq : (417.567981408 : ℝ) + ((2801 : ℝ) - 2799) * (0.125991911739 : ℝ) ≤ (417.819965232 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (417.819965232 : ℝ) - (407 : ℝ) := by norm_num
    have hchk : ((417.819965232 : ℝ) - (407 : ℝ)) * (0.1500223254 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((417.819965232 : ℝ) - (407 : ℝ)) * (0.1500223254 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2803 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (408 : ℝ) :=
      pc_const (p := 2801) (q := 2803) (k := 408) pcA_2801 pcA_2802 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (418.071949055 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2799) * (0.125991911739 : ℝ) ≤ ((2803 : ℝ) - 2799) * (0.125991911739 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2803 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125991911739 : ℝ) by norm_num]
      have hCq : (417.567981408 : ℝ) + ((2803 : ℝ) - 2799) * (0.125991911739 : ℝ) ≤ (418.071949055 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (418.071949055 : ℝ) - (408 : ℝ) := by norm_num
    have hchk : ((418.071949055 : ℝ) - (408 : ℝ)) * (0.1500223254 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((418.071949055 : ℝ) - (408 : ℝ)) * (0.1500223254 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (409 : ℝ) :=
      pc_const (p := 2803) (q := 2819) (k := 409) pcA_2803 pcA_2818 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (420.087819643 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2799) * (0.125991911739 : ℝ) ≤ ((2819 : ℝ) - 2799) * (0.125991911739 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2819 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125991911739 : ℝ) by norm_num]
      have hCq : (417.567981408 : ℝ) + ((2819 : ℝ) - 2799) * (0.125991911739 : ℝ) ≤ (420.087819643 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (420.087819643 : ℝ) - (409 : ℝ) := by norm_num
    have hchk : ((420.087819643 : ℝ) - (409 : ℝ)) * (0.1500223254 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((420.087819643 : ℝ) - (409 : ℝ)) * (0.1500223254 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2819, 2839)`. -/
private lemma hs_8 : 1 / log (2819 : ℝ) ≤ (0.125878990657 : ℝ) := by
  have hl := (lg_2819).1
  have hpos : (0 : ℝ) < log (2819 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_8 : ∀ n : ℕ, 2819 ≤ n → n < 2839 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2819 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2819 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2838 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2838))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_8
    have hpc := pcA_2838
    linarith
  have hF := F_block (a := (2819 : ℝ)) (F := (0.1496232983 : ℝ)) (by linarith [exp_two_le']) Ff_2819 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2819 : ℝ)) (C := (420.087819643 : ℝ)) (s := (0.125878990657 : ℝ))
    (by norm_num) Cb_8 hs_8
  rcases Nat.lt_or_ge n 2833 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (410 : ℝ) :=
      pc_const (p := 2819) (q := 2833) (k := 410) pcA_2819 pcA_2832 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (421.850125513 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2819) * (0.125878990657 : ℝ) ≤ ((2833 : ℝ) - 2819) * (0.125878990657 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2833 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125878990657 : ℝ) by norm_num]
      have hCq : (420.087819643 : ℝ) + ((2833 : ℝ) - 2819) * (0.125878990657 : ℝ) ≤ (421.850125513 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (421.850125513 : ℝ) - (410 : ℝ) := by norm_num
    have hchk : ((421.850125513 : ℝ) - (410 : ℝ)) * (0.1496232983 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((421.850125513 : ℝ) - (410 : ℝ)) * (0.1496232983 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2837 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (411 : ℝ) :=
      pc_const (p := 2833) (q := 2837) (k := 411) pcA_2833 pcA_2836 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (422.353641475 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2819) * (0.125878990657 : ℝ) ≤ ((2837 : ℝ) - 2819) * (0.125878990657 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2837 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125878990657 : ℝ) by norm_num]
      have hCq : (420.087819643 : ℝ) + ((2837 : ℝ) - 2819) * (0.125878990657 : ℝ) ≤ (422.353641475 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (422.353641475 : ℝ) - (411 : ℝ) := by norm_num
    have hchk : ((422.353641475 : ℝ) - (411 : ℝ)) * (0.1496232983 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((422.353641475 : ℝ) - (411 : ℝ)) * (0.1496232983 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (412 : ℝ) :=
      pc_const (p := 2837) (q := 2839) (k := 412) pcA_2837 pcA_2838 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (422.605399457 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2819) * (0.125878990657 : ℝ) ≤ ((2839 : ℝ) - 2819) * (0.125878990657 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2839 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125878990657 : ℝ) by norm_num]
      have hCq : (420.087819643 : ℝ) + ((2839 : ℝ) - 2819) * (0.125878990657 : ℝ) ≤ (422.605399457 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (422.605399457 : ℝ) - (412 : ℝ) := by norm_num
    have hchk : ((422.605399457 : ℝ) - (412 : ℝ)) * (0.1496232983 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((422.605399457 : ℝ) - (412 : ℝ)) * (0.1496232983 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2839, 2859)`. -/
private lemma hs_9 : 1 / log (2839 : ℝ) ≤ (0.125767068049 : ℝ) := by
  have hl := (lg_2839).1
  have hpos : (0 : ℝ) < log (2839 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_9 : ∀ n : ℕ, 2839 ≤ n → n < 2859 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2839 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2839 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2858 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2858))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_9
    have hpc := pcA_2858
    linarith
  have hF := F_block (a := (2839 : ℝ)) (F := (0.1492280206 : ℝ)) (by linarith [exp_two_le']) Ff_2839 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2839 : ℝ)) (C := (422.605399457 : ℝ)) (s := (0.125767068049 : ℝ))
    (by norm_num) Cb_9 hs_9
  rcases Nat.lt_or_ge n 2843 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (412 : ℝ) :=
      pc_const (p := 2839) (q := 2843) (k := 412) pcA_2839 pcA_2842 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (423.108467730 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2839) * (0.125767068049 : ℝ) ≤ ((2843 : ℝ) - 2839) * (0.125767068049 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2843 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125767068049 : ℝ) by norm_num]
      have hCq : (422.605399457 : ℝ) + ((2843 : ℝ) - 2839) * (0.125767068049 : ℝ) ≤ (423.108467730 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (423.108467730 : ℝ) - (412 : ℝ) := by norm_num
    have hchk : ((423.108467730 : ℝ) - (412 : ℝ)) * (0.1492280206 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((423.108467730 : ℝ) - (412 : ℝ)) * (0.1492280206 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2851 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (413 : ℝ) :=
      pc_const (p := 2843) (q := 2851) (k := 413) pcA_2843 pcA_2850 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (424.114604274 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2839) * (0.125767068049 : ℝ) ≤ ((2851 : ℝ) - 2839) * (0.125767068049 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2851 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125767068049 : ℝ) by norm_num]
      have hCq : (422.605399457 : ℝ) + ((2851 : ℝ) - 2839) * (0.125767068049 : ℝ) ≤ (424.114604274 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (424.114604274 : ℝ) - (413 : ℝ) := by norm_num
    have hchk : ((424.114604274 : ℝ) - (413 : ℝ)) * (0.1492280206 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((424.114604274 : ℝ) - (413 : ℝ)) * (0.1492280206 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2857 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (414 : ℝ) :=
      pc_const (p := 2851) (q := 2857) (k := 414) pcA_2851 pcA_2856 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (424.869206682 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2839) * (0.125767068049 : ℝ) ≤ ((2857 : ℝ) - 2839) * (0.125767068049 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2857 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125767068049 : ℝ) by norm_num]
      have hCq : (422.605399457 : ℝ) + ((2857 : ℝ) - 2839) * (0.125767068049 : ℝ) ≤ (424.869206682 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (424.869206682 : ℝ) - (414 : ℝ) := by norm_num
    have hchk : ((424.869206682 : ℝ) - (414 : ℝ)) * (0.1492280206 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((424.869206682 : ℝ) - (414 : ℝ)) * (0.1492280206 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (415 : ℝ) :=
      pc_const (p := 2857) (q := 2859) (k := 415) pcA_2857 pcA_2858 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (425.120740818 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2839) * (0.125767068049 : ℝ) ≤ ((2859 : ℝ) - 2839) * (0.125767068049 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2859 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125767068049 : ℝ) by norm_num]
      have hCq : (422.605399457 : ℝ) + ((2859 : ℝ) - 2839) * (0.125767068049 : ℝ) ≤ (425.120740818 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (425.120740818 : ℝ) - (415 : ℝ) := by norm_num
    have hchk : ((425.120740818 : ℝ) - (415 : ℝ)) * (0.1492280206 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((425.120740818 : ℝ) - (415 : ℝ)) * (0.1492280206 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2859, 2879)`. -/
private lemma hs_10 : 1 / log (2859 : ℝ) ≤ (0.125656127984 : ℝ) := by
  have hl := (lg_2859).1
  have hpos : (0 : ℝ) < log (2859 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_10 : ∀ n : ℕ, 2859 ≤ n → n < 2879 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2859 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2859 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2878 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2878))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_10
    have hpc := pcA_2878
    linarith
  have hF := F_block (a := (2859 : ℝ)) (F := (0.1488364372 : ℝ)) (by linarith [exp_two_le']) Ff_2859 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2859 : ℝ)) (C := (425.120740818 : ℝ)) (s := (0.125656127984 : ℝ))
    (by norm_num) Cb_10 hs_10
  rcases Nat.lt_or_ge n 2861 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (415 : ℝ) :=
      pc_const (p := 2859) (q := 2861) (k := 415) pcA_2859 pcA_2860 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (425.372053074 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2859) * (0.125656127984 : ℝ) ≤ ((2861 : ℝ) - 2859) * (0.125656127984 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2861 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125656127984 : ℝ) by norm_num]
      have hCq : (425.120740818 : ℝ) + ((2861 : ℝ) - 2859) * (0.125656127984 : ℝ) ≤ (425.372053074 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (425.372053074 : ℝ) - (415 : ℝ) := by norm_num
    have hchk : ((425.372053074 : ℝ) - (415 : ℝ)) * (0.1488364372 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((425.372053074 : ℝ) - (415 : ℝ)) * (0.1488364372 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (416 : ℝ) :=
      pc_const (p := 2861) (q := 2879) (k := 416) pcA_2861 pcA_2878 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (427.633863378 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2859) * (0.125656127984 : ℝ) ≤ ((2879 : ℝ) - 2859) * (0.125656127984 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2879 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125656127984 : ℝ) by norm_num]
      have hCq : (425.120740818 : ℝ) + ((2879 : ℝ) - 2859) * (0.125656127984 : ℝ) ≤ (427.633863378 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (427.633863378 : ℝ) - (416 : ℝ) := by norm_num
    have hchk : ((427.633863378 : ℝ) - (416 : ℝ)) * (0.1488364372 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((427.633863378 : ℝ) - (416 : ℝ)) * (0.1488364372 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2879, 2899)`. -/
private lemma hs_11 : 1 / log (2879 : ℝ) ≤ (0.125546154899 : ℝ) := by
  have hl := (lg_2879).1
  have hpos : (0 : ℝ) < log (2879 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_11 : ∀ n : ℕ, 2879 ≤ n → n < 2899 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2879 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2879 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2898 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2898))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_11
    have hpc := pcA_2898
    linarith
  have hF := F_block (a := (2879 : ℝ)) (F := (0.1484484858 : ℝ)) (by linarith [exp_two_le']) Ff_2879 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2879 : ℝ)) (C := (427.633863378 : ℝ)) (s := (0.125546154899 : ℝ))
    (by norm_num) Cb_11 hs_11
  rcases Nat.lt_or_ge n 2887 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (417 : ℝ) :=
      pc_const (p := 2879) (q := 2887) (k := 417) pcA_2879 pcA_2886 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (428.638232618 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2879) * (0.125546154899 : ℝ) ≤ ((2887 : ℝ) - 2879) * (0.125546154899 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2887 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125546154899 : ℝ) by norm_num]
      have hCq : (427.633863378 : ℝ) + ((2887 : ℝ) - 2879) * (0.125546154899 : ℝ) ≤ (428.638232618 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (428.638232618 : ℝ) - (417 : ℝ) := by norm_num
    have hchk : ((428.638232618 : ℝ) - (417 : ℝ)) * (0.1484484858 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((428.638232618 : ℝ) - (417 : ℝ)) * (0.1484484858 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2897 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (418 : ℝ) :=
      pc_const (p := 2887) (q := 2897) (k := 418) pcA_2887 pcA_2896 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (429.893694167 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2879) * (0.125546154899 : ℝ) ≤ ((2897 : ℝ) - 2879) * (0.125546154899 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2897 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125546154899 : ℝ) by norm_num]
      have hCq : (427.633863378 : ℝ) + ((2897 : ℝ) - 2879) * (0.125546154899 : ℝ) ≤ (429.893694167 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (429.893694167 : ℝ) - (418 : ℝ) := by norm_num
    have hchk : ((429.893694167 : ℝ) - (418 : ℝ)) * (0.1484484858 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((429.893694167 : ℝ) - (418 : ℝ)) * (0.1484484858 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (419 : ℝ) :=
      pc_const (p := 2897) (q := 2899) (k := 419) pcA_2897 pcA_2898 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (430.144786476 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2879) * (0.125546154899 : ℝ) ≤ ((2899 : ℝ) - 2879) * (0.125546154899 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2899 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125546154899 : ℝ) by norm_num]
      have hCq : (427.633863378 : ℝ) + ((2899 : ℝ) - 2879) * (0.125546154899 : ℝ) ≤ (430.144786476 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (430.144786476 : ℝ) - (419 : ℝ) := by norm_num
    have hchk : ((430.144786476 : ℝ) - (419 : ℝ)) * (0.1484484858 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((430.144786476 : ℝ) - (419 : ℝ)) * (0.1484484858 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2899, 2919)`. -/
private lemma hs_12 : 1 / log (2899 : ℝ) ≤ (0.125437133588 : ℝ) := by
  have hl := (lg_2899).1
  have hpos : (0 : ℝ) < log (2899 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_12 : ∀ n : ℕ, 2899 ≤ n → n < 2919 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2899 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2899 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2918 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2918))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_12
    have hpc := pcA_2918
    linarith
  have hF := F_block (a := (2899 : ℝ)) (F := (0.1480641078 : ℝ)) (by linarith [exp_two_le']) Ff_2899 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2899 : ℝ)) (C := (430.144786476 : ℝ)) (s := (0.125437133588 : ℝ))
    (by norm_num) Cb_12 hs_12
  rcases Nat.lt_or_ge n 2903 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (419 : ℝ) :=
      pc_const (p := 2899) (q := 2903) (k := 419) pcA_2899 pcA_2902 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (430.646535011 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2899) * (0.125437133588 : ℝ) ≤ ((2903 : ℝ) - 2899) * (0.125437133588 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2903 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125437133588 : ℝ) by norm_num]
      have hCq : (430.144786476 : ℝ) + ((2903 : ℝ) - 2899) * (0.125437133588 : ℝ) ≤ (430.646535011 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (430.646535011 : ℝ) - (419 : ℝ) := by norm_num
    have hchk : ((430.646535011 : ℝ) - (419 : ℝ)) * (0.1480641078 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((430.646535011 : ℝ) - (419 : ℝ)) * (0.1480641078 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2909 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (420 : ℝ) :=
      pc_const (p := 2903) (q := 2909) (k := 420) pcA_2903 pcA_2908 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (431.399157812 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2899) * (0.125437133588 : ℝ) ≤ ((2909 : ℝ) - 2899) * (0.125437133588 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2909 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125437133588 : ℝ) by norm_num]
      have hCq : (430.144786476 : ℝ) + ((2909 : ℝ) - 2899) * (0.125437133588 : ℝ) ≤ (431.399157812 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (431.399157812 : ℝ) - (420 : ℝ) := by norm_num
    have hchk : ((431.399157812 : ℝ) - (420 : ℝ)) * (0.1480641078 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((431.399157812 : ℝ) - (420 : ℝ)) * (0.1480641078 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2917 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (421 : ℝ) :=
      pc_const (p := 2909) (q := 2917) (k := 421) pcA_2909 pcA_2916 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (432.402654881 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2899) * (0.125437133588 : ℝ) ≤ ((2917 : ℝ) - 2899) * (0.125437133588 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2917 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125437133588 : ℝ) by norm_num]
      have hCq : (430.144786476 : ℝ) + ((2917 : ℝ) - 2899) * (0.125437133588 : ℝ) ≤ (432.402654881 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (432.402654881 : ℝ) - (421 : ℝ) := by norm_num
    have hchk : ((432.402654881 : ℝ) - (421 : ℝ)) * (0.1480641078 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((432.402654881 : ℝ) - (421 : ℝ)) * (0.1480641078 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (422 : ℝ) :=
      pc_const (p := 2917) (q := 2919) (k := 422) pcA_2917 pcA_2918 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (432.653529148 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2899) * (0.125437133588 : ℝ) ≤ ((2919 : ℝ) - 2899) * (0.125437133588 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2919 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125437133588 : ℝ) by norm_num]
      have hCq : (430.144786476 : ℝ) + ((2919 : ℝ) - 2899) * (0.125437133588 : ℝ) ≤ (432.653529148 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (432.653529148 : ℝ) - (422 : ℝ) := by norm_num
    have hchk : ((432.653529148 : ℝ) - (422 : ℝ)) * (0.1480641078 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((432.653529148 : ℝ) - (422 : ℝ)) * (0.1480641078 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2919, 2939)`. -/
private lemma hs_13 : 1 / log (2919 : ℝ) ≤ (0.125329049188 : ℝ) := by
  have hl := (lg_2919).1
  have hpos : (0 : ℝ) < log (2919 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_13 : ∀ n : ℕ, 2919 ≤ n → n < 2939 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2919 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2919 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2938 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2938))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_13
    have hpc := pcA_2938
    linarith
  have hF := F_block (a := (2919 : ℝ)) (F := (0.1476832483 : ℝ)) (by linarith [exp_two_le']) Ff_2919 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2919 : ℝ)) (C := (432.653529148 : ℝ)) (s := (0.125329049188 : ℝ))
    (by norm_num) Cb_13 hs_13
  rcases Nat.lt_or_ge n 2927 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (422 : ℝ) :=
      pc_const (p := 2919) (q := 2927) (k := 422) pcA_2919 pcA_2926 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (433.656161542 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2919) * (0.125329049188 : ℝ) ≤ ((2927 : ℝ) - 2919) * (0.125329049188 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2927 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125329049188 : ℝ) by norm_num]
      have hCq : (432.653529148 : ℝ) + ((2927 : ℝ) - 2919) * (0.125329049188 : ℝ) ≤ (433.656161542 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (433.656161542 : ℝ) - (422 : ℝ) := by norm_num
    have hchk : ((433.656161542 : ℝ) - (422 : ℝ)) * (0.1476832483 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((433.656161542 : ℝ) - (422 : ℝ)) * (0.1476832483 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (423 : ℝ) :=
      pc_const (p := 2927) (q := 2939) (k := 423) pcA_2927 pcA_2938 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (435.160110132 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2919) * (0.125329049188 : ℝ) ≤ ((2939 : ℝ) - 2919) * (0.125329049188 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2939 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125329049188 : ℝ) by norm_num]
      have hCq : (432.653529148 : ℝ) + ((2939 : ℝ) - 2919) * (0.125329049188 : ℝ) ≤ (435.160110132 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (435.160110132 : ℝ) - (423 : ℝ) := by norm_num
    have hchk : ((435.160110132 : ℝ) - (423 : ℝ)) * (0.1476832483 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((435.160110132 : ℝ) - (423 : ℝ)) * (0.1476832483 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2939, 2959)`. -/
private lemma hs_14 : 1 / log (2939 : ℝ) ≤ (0.125221887175 : ℝ) := by
  have hl := (lg_2939).1
  have hpos : (0 : ℝ) < log (2939 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_14 : ∀ n : ℕ, 2939 ≤ n → n < 2959 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2939 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2939 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2958 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2958))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_14
    have hpc := pcA_2958
    linarith
  have hF := F_block (a := (2939 : ℝ)) (F := (0.1473058507 : ℝ)) (by linarith [exp_two_le']) Ff_2939 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2939 : ℝ)) (C := (435.160110132 : ℝ)) (s := (0.125221887175 : ℝ))
    (by norm_num) Cb_14 hs_14
  rcases Nat.lt_or_ge n 2953 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (424 : ℝ) :=
      pc_const (p := 2939) (q := 2953) (k := 424) pcA_2939 pcA_2952 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (436.913216553 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2939) * (0.125221887175 : ℝ) ≤ ((2953 : ℝ) - 2939) * (0.125221887175 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2953 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125221887175 : ℝ) by norm_num]
      have hCq : (435.160110132 : ℝ) + ((2953 : ℝ) - 2939) * (0.125221887175 : ℝ) ≤ (436.913216553 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (436.913216553 : ℝ) - (424 : ℝ) := by norm_num
    have hchk : ((436.913216553 : ℝ) - (424 : ℝ)) * (0.1473058507 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((436.913216553 : ℝ) - (424 : ℝ)) * (0.1473058507 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2957 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (425 : ℝ) :=
      pc_const (p := 2953) (q := 2957) (k := 425) pcA_2953 pcA_2956 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (437.414104102 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2939) * (0.125221887175 : ℝ) ≤ ((2957 : ℝ) - 2939) * (0.125221887175 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2957 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125221887175 : ℝ) by norm_num]
      have hCq : (435.160110132 : ℝ) + ((2957 : ℝ) - 2939) * (0.125221887175 : ℝ) ≤ (437.414104102 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (437.414104102 : ℝ) - (425 : ℝ) := by norm_num
    have hchk : ((437.414104102 : ℝ) - (425 : ℝ)) * (0.1473058507 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((437.414104102 : ℝ) - (425 : ℝ)) * (0.1473058507 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (426 : ℝ) :=
      pc_const (p := 2957) (q := 2959) (k := 426) pcA_2957 pcA_2958 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (437.664547876 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2939) * (0.125221887175 : ℝ) ≤ ((2959 : ℝ) - 2939) * (0.125221887175 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2959 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125221887175 : ℝ) by norm_num]
      have hCq : (435.160110132 : ℝ) + ((2959 : ℝ) - 2939) * (0.125221887175 : ℝ) ≤ (437.664547876 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (437.664547876 : ℝ) - (426 : ℝ) := by norm_num
    have hchk : ((437.664547876 : ℝ) - (426 : ℝ)) * (0.1473058507 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((437.664547876 : ℝ) - (426 : ℝ)) * (0.1473058507 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2959, 2979)`. -/
private lemma hs_15 : 1 / log (2959 : ℝ) ≤ (0.125115633355 : ℝ) := by
  have hl := (lg_2959).1
  have hpos : (0 : ℝ) < log (2959 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_15 : ∀ n : ℕ, 2959 ≤ n → n < 2979 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2959 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2959 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2978 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2978))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_15
    have hpc := pcA_2978
    linarith
  have hF := F_block (a := (2959 : ℝ)) (F := (0.1469318594 : ℝ)) (by linarith [exp_two_le']) Ff_2959 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2959 : ℝ)) (C := (437.664547876 : ℝ)) (s := (0.125115633355 : ℝ))
    (by norm_num) Cb_15 hs_15
  rcases Nat.lt_or_ge n 2963 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (426 : ℝ) :=
      pc_const (p := 2959) (q := 2963) (k := 426) pcA_2959 pcA_2962 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (438.165010410 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2959) * (0.125115633355 : ℝ) ≤ ((2963 : ℝ) - 2959) * (0.125115633355 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2963 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125115633355 : ℝ) by norm_num]
      have hCq : (437.664547876 : ℝ) + ((2963 : ℝ) - 2959) * (0.125115633355 : ℝ) ≤ (438.165010410 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (438.165010410 : ℝ) - (426 : ℝ) := by norm_num
    have hchk : ((438.165010410 : ℝ) - (426 : ℝ)) * (0.1469318594 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((438.165010410 : ℝ) - (426 : ℝ)) * (0.1469318594 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2969 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (427 : ℝ) :=
      pc_const (p := 2963) (q := 2969) (k := 427) pcA_2963 pcA_2968 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (438.915704210 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2959) * (0.125115633355 : ℝ) ≤ ((2969 : ℝ) - 2959) * (0.125115633355 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2969 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125115633355 : ℝ) by norm_num]
      have hCq : (437.664547876 : ℝ) + ((2969 : ℝ) - 2959) * (0.125115633355 : ℝ) ≤ (438.915704210 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (438.915704210 : ℝ) - (427 : ℝ) := by norm_num
    have hchk : ((438.915704210 : ℝ) - (427 : ℝ)) * (0.1469318594 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((438.915704210 : ℝ) - (427 : ℝ)) * (0.1469318594 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 2971 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (428 : ℝ) :=
      pc_const (p := 2969) (q := 2971) (k := 428) pcA_2969 pcA_2970 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (439.165935477 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2959) * (0.125115633355 : ℝ) ≤ ((2971 : ℝ) - 2959) * (0.125115633355 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2971 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125115633355 : ℝ) by norm_num]
      have hCq : (437.664547876 : ℝ) + ((2971 : ℝ) - 2959) * (0.125115633355 : ℝ) ≤ (439.165935477 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (439.165935477 : ℝ) - (428 : ℝ) := by norm_num
    have hchk : ((439.165935477 : ℝ) - (428 : ℝ)) * (0.1469318594 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((439.165935477 : ℝ) - (428 : ℝ)) * (0.1469318594 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (429 : ℝ) :=
      pc_const (p := 2971) (q := 2979) (k := 429) pcA_2971 pcA_2978 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (440.166860544 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2959) * (0.125115633355 : ℝ) ≤ ((2979 : ℝ) - 2959) * (0.125115633355 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2979 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125115633355 : ℝ) by norm_num]
      have hCq : (437.664547876 : ℝ) + ((2979 : ℝ) - 2959) * (0.125115633355 : ℝ) ≤ (440.166860544 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (440.166860544 : ℝ) - (429 : ℝ) := by norm_num
    have hchk : ((440.166860544 : ℝ) - (429 : ℝ)) * (0.1469318594 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((440.166860544 : ℝ) - (429 : ℝ)) * (0.1469318594 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2979, 2999)`. -/
private lemma hs_16 : 1 / log (2979 : ℝ) ≤ (0.125010273845 : ℝ) := by
  have hl := (lg_2979).1
  have hpos : (0 : ℝ) < log (2979 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_16 : ∀ n : ℕ, 2979 ≤ n → n < 2999 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2979 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2979 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((2998 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 2998))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_16
    have hpc := pcA_2998
    linarith
  have hF := F_block (a := (2979 : ℝ)) (F := (0.1465612251 : ℝ)) (by linarith [exp_two_le']) Ff_2979 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2979 : ℝ)) (C := (440.166860544 : ℝ)) (s := (0.125010273845 : ℝ))
    (by norm_num) Cb_16 hs_16
  ·
    have hpc : primeCount (n : ℝ) = (429 : ℝ) :=
      pc_const (p := 2979) (q := 2999) (k := 429) pcA_2979 pcA_2998 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (442.667066021 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2979) * (0.125010273845 : ℝ) ≤ ((2999 : ℝ) - 2979) * (0.125010273845 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (2999 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.125010273845 : ℝ) by norm_num]
      have hCq : (440.166860544 : ℝ) + ((2999 : ℝ) - 2979) * (0.125010273845 : ℝ) ≤ (442.667066021 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (442.667066021 : ℝ) - (429 : ℝ) := by norm_num
    have hchk : ((442.667066021 : ℝ) - (429 : ℝ)) * (0.1465612251 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((442.667066021 : ℝ) - (429 : ℝ)) * (0.1465612251 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[2999, 3019)`. -/
private lemma hs_17 : 1 / log (2999 : ℝ) ≤ (0.124905795079 : ℝ) := by
  have hl := (lg_2999).1
  have hpos : (0 : ℝ) < log (2999 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_17 : ∀ n : ℕ, 2999 ≤ n → n < 3019 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (2999 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (2999 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3018 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3018))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_17
    have hpc := pcA_3018
    linarith
  have hF := F_block (a := (2999 : ℝ)) (F := (0.1461938938 : ℝ)) (by linarith [exp_two_le']) Ff_2999 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (2999 : ℝ)) (C := (442.667066021 : ℝ)) (s := (0.124905795079 : ℝ))
    (by norm_num) Cb_17 hs_17
  rcases Nat.lt_or_ge n 3001 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (430 : ℝ) :=
      pc_const (p := 2999) (q := 3001) (k := 430) pcA_2999 pcA_3000 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (442.916877612 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2999) * (0.124905795079 : ℝ) ≤ ((3001 : ℝ) - 2999) * (0.124905795079 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3001 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124905795079 : ℝ) by norm_num]
      have hCq : (442.667066021 : ℝ) + ((3001 : ℝ) - 2999) * (0.124905795079 : ℝ) ≤ (442.916877612 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (442.916877612 : ℝ) - (430 : ℝ) := by norm_num
    have hchk : ((442.916877612 : ℝ) - (430 : ℝ)) * (0.1461938938 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((442.916877612 : ℝ) - (430 : ℝ)) * (0.1461938938 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3011 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (431 : ℝ) :=
      pc_const (p := 3001) (q := 3011) (k := 431) pcA_3001 pcA_3010 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (444.165935562 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2999) * (0.124905795079 : ℝ) ≤ ((3011 : ℝ) - 2999) * (0.124905795079 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3011 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124905795079 : ℝ) by norm_num]
      have hCq : (442.667066021 : ℝ) + ((3011 : ℝ) - 2999) * (0.124905795079 : ℝ) ≤ (444.165935562 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (444.165935562 : ℝ) - (431 : ℝ) := by norm_num
    have hchk : ((444.165935562 : ℝ) - (431 : ℝ)) * (0.1461938938 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((444.165935562 : ℝ) - (431 : ℝ)) * (0.1461938938 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (432 : ℝ) :=
      pc_const (p := 3011) (q := 3019) (k := 432) pcA_3011 pcA_3018 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (445.165181923 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 2999) * (0.124905795079 : ℝ) ≤ ((3019 : ℝ) - 2999) * (0.124905795079 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3019 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124905795079 : ℝ) by norm_num]
      have hCq : (442.667066021 : ℝ) + ((3019 : ℝ) - 2999) * (0.124905795079 : ℝ) ≤ (445.165181923 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (445.165181923 : ℝ) - (432 : ℝ) := by norm_num
    have hchk : ((445.165181923 : ℝ) - (432 : ℝ)) * (0.1461938938 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((445.165181923 : ℝ) - (432 : ℝ)) * (0.1461938938 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3019, 3039)`. -/
private lemma hs_18 : 1 / log (3019 : ℝ) ≤ (0.124802183786 : ℝ) := by
  have hl := (lg_3019).1
  have hpos : (0 : ℝ) < log (3019 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_18 : ∀ n : ℕ, 3019 ≤ n → n < 3039 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3019 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3019 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3038 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3038))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_18
    have hpc := pcA_3038
    linarith
  have hF := F_block (a := (3019 : ℝ)) (F := (0.1458298153 : ℝ)) (by linarith [exp_two_le']) Ff_3019 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3019 : ℝ)) (C := (445.165181923 : ℝ)) (s := (0.124802183786 : ℝ))
    (by norm_num) Cb_18 hs_18
  rcases Nat.lt_or_ge n 3023 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (433 : ℝ) :=
      pc_const (p := 3019) (q := 3023) (k := 433) pcA_3019 pcA_3022 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (445.664390659 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3019) * (0.124802183786 : ℝ) ≤ ((3023 : ℝ) - 3019) * (0.124802183786 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3023 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124802183786 : ℝ) by norm_num]
      have hCq : (445.165181923 : ℝ) + ((3023 : ℝ) - 3019) * (0.124802183786 : ℝ) ≤ (445.664390659 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (445.664390659 : ℝ) - (433 : ℝ) := by norm_num
    have hchk : ((445.664390659 : ℝ) - (433 : ℝ)) * (0.1458298153 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((445.664390659 : ℝ) - (433 : ℝ)) * (0.1458298153 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3037 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (434 : ℝ) :=
      pc_const (p := 3023) (q := 3037) (k := 434) pcA_3023 pcA_3036 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (447.411621232 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3019) * (0.124802183786 : ℝ) ≤ ((3037 : ℝ) - 3019) * (0.124802183786 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3037 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124802183786 : ℝ) by norm_num]
      have hCq : (445.165181923 : ℝ) + ((3037 : ℝ) - 3019) * (0.124802183786 : ℝ) ≤ (447.411621232 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (447.411621232 : ℝ) - (434 : ℝ) := by norm_num
    have hchk : ((447.411621232 : ℝ) - (434 : ℝ)) * (0.1458298153 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((447.411621232 : ℝ) - (434 : ℝ)) * (0.1458298153 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (435 : ℝ) :=
      pc_const (p := 3037) (q := 3039) (k := 435) pcA_3037 pcA_3038 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (447.661225599 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3019) * (0.124802183786 : ℝ) ≤ ((3039 : ℝ) - 3019) * (0.124802183786 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3039 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124802183786 : ℝ) by norm_num]
      have hCq : (445.165181923 : ℝ) + ((3039 : ℝ) - 3019) * (0.124802183786 : ℝ) ≤ (447.661225599 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (447.661225599 : ℝ) - (435 : ℝ) := by norm_num
    have hchk : ((447.661225599 : ℝ) - (435 : ℝ)) * (0.1458298153 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((447.661225599 : ℝ) - (435 : ℝ)) * (0.1458298153 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3039, 3059)`. -/
private lemma hs_19 : 1 / log (3039 : ℝ) ≤ (0.124699426988 : ℝ) := by
  have hl := (lg_3039).1
  have hpos : (0 : ℝ) < log (3039 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_19 : ∀ n : ℕ, 3039 ≤ n → n < 3059 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3039 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3039 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3058 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3058))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_19
    have hpc := pcA_3058
    linarith
  have hF := F_block (a := (3039 : ℝ)) (F := (0.1454689401 : ℝ)) (by linarith [exp_two_le']) Ff_3039 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3039 : ℝ)) (C := (447.661225599 : ℝ)) (s := (0.124699426988 : ℝ))
    (by norm_num) Cb_19 hs_19
  rcases Nat.lt_or_ge n 3041 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (435 : ℝ) :=
      pc_const (p := 3039) (q := 3041) (k := 435) pcA_3039 pcA_3040 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (447.910624453 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3039) * (0.124699426988 : ℝ) ≤ ((3041 : ℝ) - 3039) * (0.124699426988 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3041 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124699426988 : ℝ) by norm_num]
      have hCq : (447.661225599 : ℝ) + ((3041 : ℝ) - 3039) * (0.124699426988 : ℝ) ≤ (447.910624453 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (447.910624453 : ℝ) - (435 : ℝ) := by norm_num
    have hchk : ((447.910624453 : ℝ) - (435 : ℝ)) * (0.1454689401 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((447.910624453 : ℝ) - (435 : ℝ)) * (0.1454689401 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3049 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (436 : ℝ) :=
      pc_const (p := 3041) (q := 3049) (k := 436) pcA_3041 pcA_3048 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (448.908219869 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3039) * (0.124699426988 : ℝ) ≤ ((3049 : ℝ) - 3039) * (0.124699426988 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3049 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124699426988 : ℝ) by norm_num]
      have hCq : (447.661225599 : ℝ) + ((3049 : ℝ) - 3039) * (0.124699426988 : ℝ) ≤ (448.908219869 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (448.908219869 : ℝ) - (436 : ℝ) := by norm_num
    have hchk : ((448.908219869 : ℝ) - (436 : ℝ)) * (0.1454689401 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((448.908219869 : ℝ) - (436 : ℝ)) * (0.1454689401 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (437 : ℝ) :=
      pc_const (p := 3049) (q := 3059) (k := 437) pcA_3049 pcA_3058 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (450.155214139 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3039) * (0.124699426988 : ℝ) ≤ ((3059 : ℝ) - 3039) * (0.124699426988 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3059 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124699426988 : ℝ) by norm_num]
      have hCq : (447.661225599 : ℝ) + ((3059 : ℝ) - 3039) * (0.124699426988 : ℝ) ≤ (450.155214139 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (450.155214139 : ℝ) - (437 : ℝ) := by norm_num
    have hchk : ((450.155214139 : ℝ) - (437 : ℝ)) * (0.1454689401 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((450.155214139 : ℝ) - (437 : ℝ)) * (0.1454689401 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3059, 3079)`. -/
private lemma hs_20 : 1 / log (3059 : ℝ) ≤ (0.124597511994 : ℝ) := by
  have hl := (lg_3059).1
  have hpos : (0 : ℝ) < log (3059 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_20 : ∀ n : ℕ, 3059 ≤ n → n < 3079 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3059 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3059 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3078 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3078))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_20
    have hpc := pcA_3078
    linarith
  have hF := F_block (a := (3059 : ℝ)) (F := (0.1451112169 : ℝ)) (by linarith [exp_two_le']) Ff_3059 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3059 : ℝ)) (C := (450.155214139 : ℝ)) (s := (0.124597511994 : ℝ))
    (by norm_num) Cb_20 hs_20
  rcases Nat.lt_or_ge n 3061 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (437 : ℝ) :=
      pc_const (p := 3059) (q := 3061) (k := 437) pcA_3059 pcA_3060 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (450.404409163 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3059) * (0.124597511994 : ℝ) ≤ ((3061 : ℝ) - 3059) * (0.124597511994 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3061 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124597511994 : ℝ) by norm_num]
      have hCq : (450.155214139 : ℝ) + ((3061 : ℝ) - 3059) * (0.124597511994 : ℝ) ≤ (450.404409163 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (450.404409163 : ℝ) - (437 : ℝ) := by norm_num
    have hchk : ((450.404409163 : ℝ) - (437 : ℝ)) * (0.1451112169 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((450.404409163 : ℝ) - (437 : ℝ)) * (0.1451112169 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3067 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (438 : ℝ) :=
      pc_const (p := 3061) (q := 3067) (k := 438) pcA_3061 pcA_3066 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (451.151994235 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3059) * (0.124597511994 : ℝ) ≤ ((3067 : ℝ) - 3059) * (0.124597511994 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3067 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124597511994 : ℝ) by norm_num]
      have hCq : (450.155214139 : ℝ) + ((3067 : ℝ) - 3059) * (0.124597511994 : ℝ) ≤ (451.151994235 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (451.151994235 : ℝ) - (438 : ℝ) := by norm_num
    have hchk : ((451.151994235 : ℝ) - (438 : ℝ)) * (0.1451112169 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((451.151994235 : ℝ) - (438 : ℝ)) * (0.1451112169 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (439 : ℝ) :=
      pc_const (p := 3067) (q := 3079) (k := 439) pcA_3067 pcA_3078 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (452.647164379 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3059) * (0.124597511994 : ℝ) ≤ ((3079 : ℝ) - 3059) * (0.124597511994 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3079 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124597511994 : ℝ) by norm_num]
      have hCq : (450.155214139 : ℝ) + ((3079 : ℝ) - 3059) * (0.124597511994 : ℝ) ≤ (452.647164379 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (452.647164379 : ℝ) - (439 : ℝ) := by norm_num
    have hchk : ((452.647164379 : ℝ) - (439 : ℝ)) * (0.1451112169 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((452.647164379 : ℝ) - (439 : ℝ)) * (0.1451112169 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3079, 3099)`. -/
private lemma hs_21 : 1 / log (3079 : ℝ) ≤ (0.124496426388 : ℝ) := by
  have hl := (lg_3079).1
  have hpos : (0 : ℝ) < log (3079 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_21 : ∀ n : ℕ, 3079 ≤ n → n < 3099 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3079 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3079 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3098 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3098))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_21
    have hpc := pcA_3098
    linarith
  have hF := F_block (a := (3079 : ℝ)) (F := (0.1447566031 : ℝ)) (by linarith [exp_two_le']) Ff_3079 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3079 : ℝ)) (C := (452.647164379 : ℝ)) (s := (0.124496426388 : ℝ))
    (by norm_num) Cb_21 hs_21
  rcases Nat.lt_or_ge n 3083 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (440 : ℝ) :=
      pc_const (p := 3079) (q := 3083) (k := 440) pcA_3079 pcA_3082 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (453.145150085 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3079) * (0.124496426388 : ℝ) ≤ ((3083 : ℝ) - 3079) * (0.124496426388 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3083 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124496426388 : ℝ) by norm_num]
      have hCq : (452.647164379 : ℝ) + ((3083 : ℝ) - 3079) * (0.124496426388 : ℝ) ≤ (453.145150085 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (453.145150085 : ℝ) - (440 : ℝ) := by norm_num
    have hchk : ((453.145150085 : ℝ) - (440 : ℝ)) * (0.1447566031 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((453.145150085 : ℝ) - (440 : ℝ)) * (0.1447566031 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3089 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (441 : ℝ) :=
      pc_const (p := 3083) (q := 3089) (k := 441) pcA_3083 pcA_3088 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (453.892128643 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3079) * (0.124496426388 : ℝ) ≤ ((3089 : ℝ) - 3079) * (0.124496426388 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3089 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124496426388 : ℝ) by norm_num]
      have hCq : (452.647164379 : ℝ) + ((3089 : ℝ) - 3079) * (0.124496426388 : ℝ) ≤ (453.892128643 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (453.892128643 : ℝ) - (441 : ℝ) := by norm_num
    have hchk : ((453.892128643 : ℝ) - (441 : ℝ)) * (0.1447566031 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((453.892128643 : ℝ) - (441 : ℝ)) * (0.1447566031 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (442 : ℝ) :=
      pc_const (p := 3089) (q := 3099) (k := 442) pcA_3089 pcA_3098 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (455.137092907 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3079) * (0.124496426388 : ℝ) ≤ ((3099 : ℝ) - 3079) * (0.124496426388 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3099 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124496426388 : ℝ) by norm_num]
      have hCq : (452.647164379 : ℝ) + ((3099 : ℝ) - 3079) * (0.124496426388 : ℝ) ≤ (455.137092907 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (455.137092907 : ℝ) - (442 : ℝ) := by norm_num
    have hchk : ((455.137092907 : ℝ) - (442 : ℝ)) * (0.1447566031 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((455.137092907 : ℝ) - (442 : ℝ)) * (0.1447566031 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3099, 3119)`. -/
private lemma hs_22 : 1 / log (3099 : ℝ) ≤ (0.124396158025 : ℝ) := by
  have hl := (lg_3099).1
  have hpos : (0 : ℝ) < log (3099 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_22 : ∀ n : ℕ, 3099 ≤ n → n < 3119 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3099 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3099 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3118 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3118))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_22
    have hpc := pcA_3118
    linarith
  have hF := F_block (a := (3099 : ℝ)) (F := (0.1444050489 : ℝ)) (by linarith [exp_two_le']) Ff_3099 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3099 : ℝ)) (C := (455.137092907 : ℝ)) (s := (0.124396158025 : ℝ))
    (by norm_num) Cb_22 hs_22
  rcases Nat.lt_or_ge n 3109 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (442 : ℝ) :=
      pc_const (p := 3099) (q := 3109) (k := 442) pcA_3099 pcA_3108 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (456.381054488 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3099) * (0.124396158025 : ℝ) ≤ ((3109 : ℝ) - 3099) * (0.124396158025 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3109 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124396158025 : ℝ) by norm_num]
      have hCq : (455.137092907 : ℝ) + ((3109 : ℝ) - 3099) * (0.124396158025 : ℝ) ≤ (456.381054488 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (456.381054488 : ℝ) - (442 : ℝ) := by norm_num
    have hchk : ((456.381054488 : ℝ) - (442 : ℝ)) * (0.1444050489 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((456.381054488 : ℝ) - (442 : ℝ)) * (0.1444050489 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (443 : ℝ) :=
      pc_const (p := 3109) (q := 3119) (k := 443) pcA_3109 pcA_3118 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (457.625016068 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3099) * (0.124396158025 : ℝ) ≤ ((3119 : ℝ) - 3099) * (0.124396158025 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3119 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124396158025 : ℝ) by norm_num]
      have hCq : (455.137092907 : ℝ) + ((3119 : ℝ) - 3099) * (0.124396158025 : ℝ) ≤ (457.625016068 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (457.625016068 : ℝ) - (443 : ℝ) := by norm_num
    have hchk : ((457.625016068 : ℝ) - (443 : ℝ)) * (0.1444050489 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((457.625016068 : ℝ) - (443 : ℝ)) * (0.1444050489 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3119, 3139)`. -/
private lemma hs_23 : 1 / log (3119 : ℝ) ≤ (0.124296695019 : ℝ) := by
  have hl := (lg_3119).1
  have hpos : (0 : ℝ) < log (3119 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_23 : ∀ n : ℕ, 3119 ≤ n → n < 3139 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3119 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3119 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3138 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3138))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_23
    have hpc := pcA_3138
    linarith
  have hF := F_block (a := (3119 : ℝ)) (F := (0.1440565082 : ℝ)) (by linarith [exp_two_le']) Ff_3119 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3119 : ℝ)) (C := (457.625016068 : ℝ)) (s := (0.124296695019 : ℝ))
    (by norm_num) Cb_23 hs_23
  rcases Nat.lt_or_ge n 3121 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (444 : ℝ) :=
      pc_const (p := 3119) (q := 3121) (k := 444) pcA_3119 pcA_3120 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (457.873609459 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3119) * (0.124296695019 : ℝ) ≤ ((3121 : ℝ) - 3119) * (0.124296695019 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3121 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124296695019 : ℝ) by norm_num]
      have hCq : (457.625016068 : ℝ) + ((3121 : ℝ) - 3119) * (0.124296695019 : ℝ) ≤ (457.873609459 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (457.873609459 : ℝ) - (444 : ℝ) := by norm_num
    have hchk : ((457.873609459 : ℝ) - (444 : ℝ)) * (0.1440565082 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((457.873609459 : ℝ) - (444 : ℝ)) * (0.1440565082 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3137 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (445 : ℝ) :=
      pc_const (p := 3121) (q := 3137) (k := 445) pcA_3121 pcA_3136 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (459.862356579 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3119) * (0.124296695019 : ℝ) ≤ ((3137 : ℝ) - 3119) * (0.124296695019 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3137 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124296695019 : ℝ) by norm_num]
      have hCq : (457.625016068 : ℝ) + ((3137 : ℝ) - 3119) * (0.124296695019 : ℝ) ≤ (459.862356579 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (459.862356579 : ℝ) - (445 : ℝ) := by norm_num
    have hchk : ((459.862356579 : ℝ) - (445 : ℝ)) * (0.1440565082 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((459.862356579 : ℝ) - (445 : ℝ)) * (0.1440565082 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (446 : ℝ) :=
      pc_const (p := 3137) (q := 3139) (k := 446) pcA_3137 pcA_3138 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (460.110949969 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3119) * (0.124296695019 : ℝ) ≤ ((3139 : ℝ) - 3119) * (0.124296695019 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3139 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124296695019 : ℝ) by norm_num]
      have hCq : (457.625016068 : ℝ) + ((3139 : ℝ) - 3119) * (0.124296695019 : ℝ) ≤ (460.110949969 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (460.110949969 : ℝ) - (446 : ℝ) := by norm_num
    have hchk : ((460.110949969 : ℝ) - (446 : ℝ)) * (0.1440565082 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((460.110949969 : ℝ) - (446 : ℝ)) * (0.1440565082 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3139, 3159)`. -/
private lemma hs_24 : 1 / log (3139 : ℝ) ≤ (0.124198025745 : ℝ) := by
  have hl := (lg_3139).1
  have hpos : (0 : ℝ) < log (3139 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_24 : ∀ n : ℕ, 3139 ≤ n → n < 3159 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3139 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3139 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3158 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3158))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_24
    have hpc := pcA_3158
    linarith
  have hF := F_block (a := (3139 : ℝ)) (F := (0.1437109403 : ℝ)) (by linarith [exp_two_le']) Ff_3139 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3139 : ℝ)) (C := (460.110949969 : ℝ)) (s := (0.124198025745 : ℝ))
    (by norm_num) Cb_24 hs_24
  ·
    have hpc : primeCount (n : ℝ) = (446 : ℝ) :=
      pc_const (p := 3139) (q := 3159) (k := 446) pcA_3139 pcA_3158 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (462.594910484 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3139) * (0.124198025745 : ℝ) ≤ ((3159 : ℝ) - 3139) * (0.124198025745 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3159 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124198025745 : ℝ) by norm_num]
      have hCq : (460.110949969 : ℝ) + ((3159 : ℝ) - 3139) * (0.124198025745 : ℝ) ≤ (462.594910484 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (462.594910484 : ℝ) - (446 : ℝ) := by norm_num
    have hchk : ((462.594910484 : ℝ) - (446 : ℝ)) * (0.1437109403 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((462.594910484 : ℝ) - (446 : ℝ)) * (0.1437109403 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- The table on `[3159, 3169)`. -/
private lemma hs_25 : 1 / log (3159 : ℝ) ≤ (0.124100106800 : ℝ) := by
  have hl := (lg_3159).1
  have hpos : (0 : ℝ) < log (3159 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma blk_25 : ∀ n : ℕ, 3159 ≤ n → n < 3169 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  have hmonoL : liPV (3159 : ℝ) ≤ liPV (n : ℝ) :=
    BrentRangeS63.liPV_mono (3159 : ℝ) (n : ℝ) (by norm_num) (by exact_mod_cast h1)
  have hmonoP : primeCount (n : ℝ) ≤ primeCount ((3168 : ℕ) : ℝ) :=
    pc_mono (by exact_mod_cast (by omega : n ≤ 3168))
  have hfirst : 0 < liPV (n : ℝ) - primeCount (n : ℝ) := by
    have hL := Lb_25
    have hpc := pcA_3168
    linarith
  have hF := F_block (a := (3159 : ℝ)) (F := (0.1433682685 : ℝ)) (by linarith [exp_two_le']) Ff_3159 (n : ℝ)
    (by exact_mod_cast h1)
  refine ⟨hfirst, ?_⟩
  have hup := li_up_block (a := (3159 : ℝ)) (C := (462.555011200 : ℝ)) (s := (0.124100106800 : ℝ))
    (by norm_num) Cb_25 hs_25
  rcases Nat.lt_or_ge n 3162 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (446 : ℝ) :=
      pc_const (p := 3159) (q := 3163) (k := 446) pcA_3159 pcA_3162 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (462.927311521 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3159) * (0.124100106800 : ℝ) ≤ ((3162 : ℝ) - 3159) * (0.124100106800 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3162 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124100106800 : ℝ) by norm_num]
      have hCq : (462.555011200 : ℝ) + ((3162 : ℝ) - 3159) * (0.124100106800 : ℝ) ≤ (462.927311521 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (462.927311521 : ℝ) - (446 : ℝ) := by norm_num
    have hchk : ((462.927311521 : ℝ) - (446 : ℝ)) * (0.1433682685 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((462.927311521 : ℝ) - (446 : ℝ)) * (0.1433682685 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3163 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (446 : ℝ) :=
      pc_const (p := 3159) (q := 3163) (k := 446) pcA_3159 pcA_3162 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (463.051411628 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3159) * (0.124100106800 : ℝ) ≤ ((3163 : ℝ) - 3159) * (0.124100106800 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3163 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124100106800 : ℝ) by norm_num]
      have hCq : (462.555011200 : ℝ) + ((3163 : ℝ) - 3159) * (0.124100106800 : ℝ) ≤ (463.051411628 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (463.051411628 : ℝ) - (446 : ℝ) := by norm_num
    have hchk : ((463.051411628 : ℝ) - (446 : ℝ)) * (0.1433171532 : ℝ) < 2.444 := by norm_num
    have hFb := F_block (a := (3162 : ℝ)) (F := (0.1433171532 : ℝ)) (by linarith [exp_two_le']) Ff_3162 (n : ℝ) (by exact_mod_cast (by omega))
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((463.051411628 : ℝ) - (446 : ℝ)) * (0.1433171532 : ℝ) :=
      mul_le_mul (by linarith) hFb hnn hpos'
    linarith [hstep, hchk]
  rcases Nat.lt_or_ge n 3167 with h | h
  ·
    have hpc : primeCount (n : ℝ) = (447 : ℝ) :=
      pc_const (p := 3163) (q := 3167) (k := 447) pcA_3163 pcA_3166 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (463.547812055 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3159) * (0.124100106800 : ℝ) ≤ ((3167 : ℝ) - 3159) * (0.124100106800 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3167 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124100106800 : ℝ) by norm_num]
      have hCq : (462.555011200 : ℝ) + ((3167 : ℝ) - 3159) * (0.124100106800 : ℝ) ≤ (463.547812055 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (463.547812055 : ℝ) - (447 : ℝ) := by norm_num
    have hchk : ((463.547812055 : ℝ) - (447 : ℝ)) * (0.1433682685 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((463.547812055 : ℝ) - (447 : ℝ)) * (0.1433682685 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
  · 
    have hpc : primeCount (n : ℝ) = (448 : ℝ) :=
      pc_const (p := 3167) (q := 3169) (k := 448) pcA_3167 pcA_3168 (by omega) (by omega)
    have hli : liPV (((n + 1 : ℕ)) : ℝ) ≤ (463.796012268 : ℝ) := by
      have h0 := hup ((n : ℝ) + 1) (by exact_mod_cast (by omega))
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have hle : ((n : ℝ) + 1 - 3159) * (0.124100106800 : ℝ) ≤ ((3169 : ℝ) - 3159) * (0.124100106800 : ℝ) := by
        have h3 : (n : ℝ) + 1 ≤ (3169 : ℝ) := by exact_mod_cast (by omega)
        nlinarith [show (0 : ℝ) ≤ (0.124100106800 : ℝ) by norm_num]
      have hCq : (462.555011200 : ℝ) + ((3169 : ℝ) - 3159) * (0.124100106800 : ℝ) ≤ (463.796012268 : ℝ) := by norm_num
      linarith
    have hpos' : (0 : ℝ) ≤ (463.796012268 : ℝ) - (448 : ℝ) := by norm_num
    have hchk : ((463.796012268 : ℝ) - (448 : ℝ)) * (0.1433682685 : ℝ) < 2.444 := by norm_num
    have hnn : (0 : ℝ) ≤ log (n : ℝ) / sqrt (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    rw [mul_div_assoc]
    have hstep : (liPV (((n + 1 : ℕ)) : ℝ) - primeCount (n : ℝ)) * (log (n : ℝ) / sqrt (n : ℝ)) ≤
        ((463.796012268 : ℝ) - (448 : ℝ)) * (0.1433682685 : ℝ) :=
      mul_le_mul (by linarith) hF hnn hpos'
    linarith [hstep, hchk]
/-- (6.20) with `2.444` on the integers of `[2659, 3169)`, from the block table above. -/
private lemma table_6_20_low_int_proved : ∀ n : ℕ, 2659 ≤ n → n < 3169 →
    (0 < liPV (n : ℝ) - primeCount (n : ℝ)) ∧
      (liPV ((n + 1 : ℕ) : ℝ) - primeCount (n : ℝ)) * log (n : ℝ) / sqrt (n : ℝ) < 2.444 := by
  intro n h1 h2
  rcases Nat.lt_or_ge n 2679 with h | h
  · exact blk_0 n h1 h
  rcases Nat.lt_or_ge n 2699 with h | h
  · exact blk_1 n (by omega) h
  rcases Nat.lt_or_ge n 2719 with h | h
  · exact blk_2 n (by omega) h
  rcases Nat.lt_or_ge n 2739 with h | h
  · exact blk_3 n (by omega) h
  rcases Nat.lt_or_ge n 2759 with h | h
  · exact blk_4 n (by omega) h
  rcases Nat.lt_or_ge n 2779 with h | h
  · exact blk_5 n (by omega) h
  rcases Nat.lt_or_ge n 2799 with h | h
  · exact blk_6 n (by omega) h
  rcases Nat.lt_or_ge n 2819 with h | h
  · exact blk_7 n (by omega) h
  rcases Nat.lt_or_ge n 2839 with h | h
  · exact blk_8 n (by omega) h
  rcases Nat.lt_or_ge n 2859 with h | h
  · exact blk_9 n (by omega) h
  rcases Nat.lt_or_ge n 2879 with h | h
  · exact blk_10 n (by omega) h
  rcases Nat.lt_or_ge n 2899 with h | h
  · exact blk_11 n (by omega) h
  rcases Nat.lt_or_ge n 2919 with h | h
  · exact blk_12 n (by omega) h
  rcases Nat.lt_or_ge n 2939 with h | h
  · exact blk_13 n (by omega) h
  rcases Nat.lt_or_ge n 2959 with h | h
  · exact blk_14 n (by omega) h
  rcases Nat.lt_or_ge n 2979 with h | h
  · exact blk_15 n (by omega) h
  rcases Nat.lt_or_ge n 2999 with h | h
  · exact blk_16 n (by omega) h
  rcases Nat.lt_or_ge n 3019 with h | h
  · exact blk_17 n (by omega) h
  rcases Nat.lt_or_ge n 3039 with h | h
  · exact blk_18 n (by omega) h
  rcases Nat.lt_or_ge n 3059 with h | h
  · exact blk_19 n (by omega) h
  rcases Nat.lt_or_ge n 3079 with h | h
  · exact blk_20 n (by omega) h
  rcases Nat.lt_or_ge n 3099 with h | h
  · exact blk_21 n (by omega) h
  rcases Nat.lt_or_ge n 3119 with h | h
  · exact blk_22 n (by omega) h
  rcases Nat.lt_or_ge n 3139 with h | h
  · exact blk_23 n (by omega) h
  rcases Nat.lt_or_ge n 3159 with h | h
  · exact blk_24 n (by omega) h
  · exact blk_25 n (by omega) h2

/-- PROVED here (was LEAF): Schoenfeld 1976 p. 340, second column of the table behind "(6.20)
with 2.523 replaced by 2.444" for `2659 ≤ x < 3169`. For every integer `n` with `2659 ≤ n < 3169`:
`(li (n+1) - π n) log n / √n < 2.444`. Numerically the maximum is `2.4436193`, at `n = 3162`, a
margin of `0.00038`; the block table above resolves it with `li 3159` enclosed to `10⁻⁴` through
`li_piece_S114p` at `N = 32`. -/
theorem second_column : ∀ n : ℕ, 2659 ≤ n → n < 3169 →
    (liPV (n + 1) - primeCount n) * log n / √n < 2.444 := by
  intro n h1 h2
  have h := (table_6_20_low_int_proved n h1 h2).2
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The exact statement of the LEAF `SchoenfeldFiniteS70.table_6_20_low_int`. PROVED from
`first_column`, which rests on the LEAFs of lean, and `second_column`. -/
theorem table_6_20_low_int_T76 : ∀ n : ℕ, 2659 ≤ n → n < 3169 →
    0 < liPV n - primeCount n ∧
      (liPV (n + 1) - primeCount n) * log n / √n < 2.444 :=
  fun n h1 h2 => ⟨first_column n h1 h2, second_column n h1 h2⟩

/-! ### (6.20) with 2.444 on `[2659, 3169)` -/

/-- LEAF: Schoenfeld 1976 p. 340, the numerical table behind "(6.20) with 2.523 replaced by
2.444" for `2659 ≤ x < 3169`, evaluated at the integers. MEDIUM. For every integer `n` with
`2659 ≤ n < 3169`: `li n - π n > 0` and `(li (n+1) - π n) log n / √n < 2.444`.
Numerically the minimum of `li n - π n` is about 9.05 and the maximum of the second quantity
is about 2.44362, a thin margin of about 0.0004. -/
theorem table_6_20_low_int : ∀ n : ℕ, 2659 ≤ n → n < 3169 →
    0 < liPV n - primeCount n ∧
      (liPV (n + 1) - primeCount n) * log n / √n < 2.444 :=
  fun n h1 h2 => table_6_20_low_int_T76 n h1 h2

/-- `primeCount x` only depends on `⌊x⌋₊`. -/
lemma primeCount_floor (x : ℝ) : primeCount x = primeCount (⌊x⌋₊ : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]

/-- `exp 2 ≤ 2659`. -/
lemma exp_two_le : exp 2 ≤ 2659 := by
  have h : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  have h1 := exp_one_lt_d9
  have h0 := exp_pos 1
  nlinarith

/-- Schoenfeld 1976 p. 340, (6.20) with 2.444 on `2659 ≤ x < 3169`. PROVED from the LEAF
`table_6_20_low_int`, monotonicity of `li` and the decrease of `log x / √x` for `x ≥ e²`. -/
theorem display_6_20_low_of_leaf : ∀ x : ℝ, 2659 ≤ x → x < 3169 →
    0 < (liPV x - primeCount x) * log x / √x ∧
      (liPV x - primeCount x) * log x / √x < 2.444 := by
  intro x h1 h2
  have hx0 : (0 : ℝ) ≤ x := by linarith
  set n := ⌊x⌋₊ with hn
  have hn1 : 2659 ≤ n := Nat.le_floor (by exact_mod_cast h1)
  have hn2 : n < 3169 := (Nat.floor_lt hx0).mpr (by exact_mod_cast h2)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hnR : (2659 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨t0, t1⟩ := table_6_20_low_int n hn1 hn2
  rw [primeCount_floor x, ← hn]
  have hm1 := BrentRangeS63.liPV_mono (n : ℝ) x (by linarith) hnx
  have hm2 := BrentRangeS63.liPV_mono x ((n : ℝ) + 1) (by linarith) hxn.le
  have hl : 0 < log x := log_pos (by linarith)
  have hs : 0 < √x := sqrt_pos.mpr (by linarith)
  have hA : 0 < liPV x - primeCount (n : ℝ) := by linarith
  refine ⟨by positivity, ?_⟩
  have e2 := exp_two_le
  have hanti : log x / √x ≤ log (n : ℝ) / √(n : ℝ) :=
    Real.log_div_sqrt_antitoneOn (show exp 2 ≤ (n : ℝ) by linarith)
      (show exp 2 ≤ x by linarith) hnx
  have hh : 0 < log x / √x := div_pos hl hs
  rw [mul_div_assoc] at t1 ⊢
  calc (liPV x - primeCount (n : ℝ)) * (log x / √x)
      ≤ (liPV ((n : ℝ) + 1) - primeCount (n : ℝ)) * (log (n : ℝ) / √(n : ℝ)) := by
        apply mul_le_mul (by linarith) hanti hh.le (by linarith)
    _ < 2.444 := t1


end

end LeanLab.BS2022GRH.SchoenfeldFiniteS70

#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.liPV_2657_encl
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.trial_iff
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.card_primes_2658
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.primeCount_eq_384
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.log_ge_787
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.liPV_incr
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.direct_2657_of_leaf
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.primeCount_floor
#print axioms LeanLab.BS2022GRH.SchoenfeldFiniteS70.display_6_20_low_of_leaf
