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

/-! ### (6.20) with 2.444 on `[2659, 3169)` -/

/-- LEAF: Schoenfeld 1976 p. 340, the numerical table behind "(6.20) with 2.523 replaced by
2.444" for `2659 ≤ x < 3169`, evaluated at the integers. MEDIUM. For every integer `n` with
`2659 ≤ n < 3169`: `li n - π n > 0` and `(li (n+1) - π n) log n / √n < 2.444`.
Numerically the minimum of `li n - π n` is about 9.05 and the maximum of the second quantity
is about 2.44362, a thin margin of about 0.0004. -/
theorem table_6_20_low_int : ∀ n : ℕ, 2659 ≤ n → n < 3169 →
    0 < liPV n - primeCount n ∧
      (liPV (n + 1) - primeCount n) * log n / √n < 2.444 := by
  sorry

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
