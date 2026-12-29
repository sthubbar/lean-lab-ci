import LeanLab.LPZ2007.IwaniecSymmetry939
import LeanLab.PNTPort.DirichletZF.Page

/-!
Simplicity of the real exceptional zero in Iwaniec 1974, page 97.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.IwaniecFaithful

open Complex Set Metric MeasureTheory Finset
open LeanLab.PNTPort.DirichletZF

set_option maxHeartbeats 1000000

/-- An explicit real-axis version of the zeta logarithmic derivative bound,
from the first Euler summation remainder at cutoff one. This is used in the
simplicity argument for Iwaniec 1974, page 97, Theorem 2. -/
theorem neg_riemannZeta_logDeriv_re_le_t939 {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    -(deriv riemannZeta (1 + (d : ℂ)) / riemannZeta (1 + (d : ℂ))).re ≤ 1 / d + 3 := by
  let s : ℂ := 1 + (d : ℂ)
  let F (x : ℝ) : ℂ := (⌊x⌋ + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1)
  let U := ∫ x in Ioi (1 : ℝ), F x
  let V := ∫ x in Ioi (1 : ℝ), F x * (- (Real.log x : ℂ))
  have hsre : s.re = 1 + d := by simp [s]
  have hsi : s.im = 0 := by simp [s]
  have hs0 : 0 < s.re := by rw [hsre]; linarith
  have hsn : s ≠ 0 := fun h => hs0.ne' (by simp [h])
  have hso : s ≠ 1 := fun h => by
    have h' := congrArg Complex.re h
    rw [hsre, Complex.one_re] at h'
    linarith
  have hf (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) : ‖F x‖ ≤ (1 / 2) * x ^ (-d - 2) := by
    have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1).trans hx
    have hf' : |(⌊x⌋ : ℝ) + 1 / 2 - x| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
    have hc : (⌊x⌋ + 1 / 2 - (x : ℂ)) = (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by
      push_cast
      norm_num
    dsimp [F]
    rw [norm_mul, hc, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.sub_re, Complex.neg_re, hsre, Complex.one_re]
    rw [show -(1 + d) - 1 = -d - 2 by ring]
    exact mul_le_mul_of_nonneg_right hf' (Real.rpow_nonneg hx0.le (-d - 2))
  have hU : ‖U‖ ≤ 1 / (2 * (1 + d)) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (show -d - 2 < -1 by linarith) (by norm_num : 0 < (1 : ℝ))).const_mul (1 / 2)
    have hh := norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioi).mono hf)
    apply hh.trans
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -d - 2 < -1) (by norm_num),
      Real.one_rpow]
    rw [show -d - 2 + 1 = -(1 + d) by ring, div_neg, neg_div, neg_neg, one_div_mul_one_div]
  have hV : ‖V‖ ≤ 1 / (d + 1 / 2) := by
    have hf' (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
        ‖F x * (- (Real.log x : ℂ))‖ ≤ x ^ (-d - 3 / 2) := by
      have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1).trans hx
      have hlog₀ : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hlog : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
        have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
        rw [Real.log_sqrt hx0.le, Real.sqrt_eq_rpow] at hh
        linarith
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog₀]
      calc
        _ ≤ ((1 / 2) * x ^ (-d - 2)) * (2 * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul (hf x hx) hlog hlog₀ (by positivity)
        _ = x ^ (-d - 2) * x ^ (1 / 2 : ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
    have hi := integrableOn_Ioi_rpow_of_lt (show -d - 3 / 2 < -1 by linarith) (by norm_num : 0 < (1 : ℝ))
    have hh := norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioi).mono hf')
    apply hh.trans
    rw [integral_Ioi_rpow_of_lt (by linarith : -d - 3 / 2 < -1) (by norm_num),
      Real.one_rpow]
    rw [show -d - 3 / 2 + 1 = -(d + 1 / 2) by ring, div_neg, neg_div, neg_neg]
  have hζ : riemannZeta s = 1 / 2 + 1 / (d : ℂ) + s * U := by
    rw [← Zeta0EqZeta (N := 1) (by decide) hs0 hso, riemannZeta0_apply]
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Nat.cast_one, zero_cpow hsn, div_zero, zero_add, one_cpow, div_one, neg_div]
    rw [show -(s + 1) = -s - 1 by ring]
    change 1 + (-(1 / (1 - s)) - (1 / 2 : ℂ) + s * U) = _
    rw [show 1 - s = -(d : ℂ) by unfold s; ring, div_neg, neg_neg]
    ring
  have hζ' : deriv riemannZeta s = -(1 / (d : ℂ) ^ 2) + U + s * V := by
    rw [← DerivZeta0EqDerivZeta (N := 1) (by decide) hs0 hso,
      (HasDerivAtZeta0 (N := 1) (by decide) hs0 hso).deriv]
    simp only [ζ₀', Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Nat.cast_one, Real.log_zero, Real.log_one, Complex.ofReal_zero, mul_zero, zero_add,
      one_cpow, one_mul, add_zero]
    rw [show 1 - s = -(d : ℂ) by unfold s; ring, neg_sq]
    simp only [zero_mul, zero_div, add_zero]
    change -1 / (d : ℂ) ^ 2 + (U + s * V) = _
    ring
  have hUc : -(1 / (2 * (1 + d))) ≤ U.re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm U).trans hU)
  have hVc : -(1 / (d + 1 / 2)) ≤ V.re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm V).trans hV)
  have hz_im : (riemannZeta s).im = 0 := by
    have h := congrArg Complex.im (riemannZeta_conj s)
    rw [show (starRingEnd ℂ) s = s by simp [s], Complex.conj_im] at h
    linarith
  have hlower : 1 / d ≤ (riemannZeta s).re := by
    have h := mul_le_mul_of_nonneg_left hUc (by linarith : 0 ≤ 1 + d)
    have hhalf : (1 + d) * (-(1 / (2 * (1 + d)))) = -(1 / 2) := by field_simp
    rw [hhalf] at h
    rw [hζ]
    simp only [Complex.add_re, Complex.div_ofReal_re, Complex.one_re, Complex.mul_re, hsre, hsi, zero_mul, sub_zero]
    norm_num
    linarith
  have hzd : -(deriv riemannZeta s).re ≤ 1 / d ^ 2 + 3 := by
    have h₁ : -(1 / (2 * (1 + d))) ≥ -(1 / 2) := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith : (2 : ℝ) ≤ 2 * (1 + d))
      linarith
    have h₂ : -(2 : ℝ) ≤ (1 + d) * V.re := by
      have hh := mul_le_mul_of_nonneg_left hVc (by linarith : 0 ≤ 1 + d)
      have haux : -(2 : ℝ) ≤ (1 + d) * (-(1 / (d + 1 / 2))) := by
        rw [mul_neg, neg_le_neg_iff, mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      exact haux.trans hh
    rw [hζ']
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.one_re, hsre, hsi, zero_mul, sub_zero]
    linarith only [h₁, h₂, hUc]
  have hzre : 0 < (riemannZeta s).re := (one_div_pos.mpr hd).trans_le hlower
  have hratio : (deriv riemannZeta s / riemannZeta s).re =
      (deriv riemannZeta s).re / (riemannZeta s).re := by
    rw [Complex.div_re, Complex.normSq_apply, hz_im]
    ring_nf
    field_simp
  change -(deriv riemannZeta s / riemannZeta s).re ≤ _
  rw [hratio, ← neg_div]
  calc
    _ ≤ (1 / d ^ 2 + 3) / (riemannZeta s).re := div_le_div_of_nonneg_right hzd hzre.le
    _ ≤ (1 / d ^ 2 + 3) / (1 / d) :=
      div_le_div_of_nonneg_left (by positivity) (one_div_pos.mpr hd) hlower
    _ = 1 / d + 3 * d := by field_simp
    _ ≤ _ := by linarith

/-- A logarithmic derivative estimate on the smaller evaluation disk at
one. The radii give constant 1000 in the normalized Borel-Carathéodory
argument used for the real zero in Iwaniec 1974, page 97. -/
theorem dirichlet_shift_logderiv_with_sum_t939 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) {d : ℝ}
    (hd : d ∈ Set.Ioo 0 1) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
        DirichletCharacter.LFunction χ (1 + d + I * t)).re ≤
      1000 * Real.log (Bt q t) -
        (∑ ρ ∈ Tset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℂ) /
          ((d : ℂ) - 1 / 2 - ρ)).re := by
  let z := (d : ℂ) - 1 / 2
  let f := fShift χ t
  let g (w : ℂ) := f w / f 0
  have f0 : f 0 ≠ 0 := fShift_zero_ne χ t
  obtain ⟨hzold, he⟩ := shift_setup hχ t hd
  have hz : z ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff]
    have h : z = ((d - 1 / 2 : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hd.1, hd.2]
  have gAnalytic : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) :=
    fun w _ ↦ (fShift_analyticAt hχ t w).div_const
  have g0 : g 0 = 1 := by simp [g, f0]
  have hzeros (R : ℝ) : SetOfZeros R g = SetOfZeros R f := by
    ext ρ
    simp [SetOfZeros, g, f0]
  have gFinite : (SetOfZeros 1 g).Finite := by
    rw [hzeros]
    exact fShift_finite_zeros hχ t
  have gBound (w : ℂ) (hw : ‖w‖ ≤ 5 / 6) : ‖g w‖ ≤ Bt q t := by
    have h₁ := norm_LFunction_disc hχ t hw
    have h₂ := norm_LFunction_ge χ t
    have hb : (1 : ℝ) ≤ Z * ‖f 0‖ := by
      have h : f 0 = DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t) := by
        simp [f, fShift]
      rw [h, mul_comm]
      exact (div_le_iff₀ Z_pos).mp h₂
    have hp : 0 < ‖f 0‖ := norm_pos_iff.mpr f0
    rw [show g w = f w / f 0 from rfl, norm_div, div_le_iff₀ hp]
    unfold Bt
    calc
      ‖f w‖ ≤ 2 * (q : ℝ) * (|t| + 3) := h₁
      _ ≤ (2 * (q : ℝ) * (|t| + 3)) * (Z * ‖f 0‖) :=
        le_mul_of_one_le_right (by positivity) hb
      _ = _ := by ring
  have hzg : z ∈ closedBall (0 : ℂ) (1 / 2) \ SetOfZeros (4 / 5) g := by
    rw [hzeros]
    exact ⟨hz, hzold.2⟩
  have key := FinalBound (one_lt_Bt t) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (3 / 4 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 5 / 6)
    (by norm_num : (5 / 6 : ℝ) < 1) gAnalytic g0 gFinite gBound hzg
  have hset : (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) gFinite).toFinset =
      Tset hχ t := by
    unfold Tset
    simp only [Set.Finite.toFinset_inj]
    exact hzeros _
  have hderiv : deriv g z / g z = deriv f z / f z := by
    have hh : deriv g z = deriv f z / f 0 := by
      simp only [g]
      rw [deriv_div_const]
    rw [hh]
    simp only [g]
    field_simp
  have hord (ρ : ℂ) : analyticOrderNatAt g ρ = analyticOrderNatAt f ρ :=
    analyticOrderNatAt_fun_div_const f0 (fShift_analyticAt hχ t ρ)
  rw [hset, hderiv] at key
  simp_rw [hord] at key
  have hd' : deriv f z = deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) := by
    change deriv (fun w ↦ DirichletCharacter.LFunction χ (w + ((3 : ℂ) / 2 + I * t))) z = _
    rw [deriv_comp_add_const, he]
  have hv : f z = DirichletCharacter.LFunction χ (1 + d + I * t) := by
    change DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t)) = _
    rw [he]
  rw [hd', hv] at key
  have hl : 1 / 25 ≤ Real.log ((5 / 6 : ℝ) / (4 / 5)) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24 / 25)
    have hi : Real.log (24 / 25 : ℝ) = -Real.log ((5 / 6 : ℝ) / (4 / 5)) := by
      rw [← Real.log_inv]
      norm_num
    rw [hi] at h
    linarith
  have hk : 16 * (3 / 4 : ℝ) ^ 2 / (3 / 4 - 1 / 2) ^ 3 +
      1 / (((5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5) * Real.log ((5 / 6) / (4 / 5))) ≤ 1000 := by
    have hh : 49 / 720 * (1 / 25 : ℝ) ≤ 49 / 720 * Real.log ((5 / 6) / (4 / 5)) :=
      mul_le_mul_of_nonneg_left hl (by norm_num)
    have hh' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 49 / 720 * (1 / 25)) hh
    norm_num1
    norm_num1 at hh'
    linarith only [hh']
  have hkey := key.trans (mul_le_mul_of_nonneg_right hk (Real.log_nonneg (one_lt_Bt t).le))
  have hh := (Complex.re_le_norm _).trans ((norm_neg (_ : ℂ)).le.trans hkey)
  rw [neg_sub, sub_re] at hh
  linarith only [hh]

/-- The comparison series for the Dirichlet log derivative is at most three
by the decreasing integral test. Iwaniec 1974, page 97. -/
theorem dirichlet_Z_le_three_t939 : Z ≤ 3 := by
  let f (x : ℝ) := x ^ (-3 / 2 : ℝ)
  have hant : AntitoneOn f (Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by norm_num)
  have hI : IntegrableOn f (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := f) 1
    (by simpa only [Nat.cast_one] using hant) (by simpa only [Nat.cast_one] using hI)
    (fun x hx => Real.rpow_nonneg
      (show 0 ≤ x from zero_le_one.trans (by exact_mod_cast (mem_Ioi.mp hx).le)) _)
  simp only [Nat.cast_one] at htail
  have hI₂ : ∫ x in Ioi (1 : ℝ), f x = 2 := by
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one]
    norm_num
  have htail' : (∑' n : ℕ, ‖LSeries.term 1 ((3 : ℂ) / 2) (n + 2)‖) ≤ 2 := by
    rw [← hI₂]
    convert htail using 1
    apply tsum_congr
    intro n
    rw [LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0), Pi.one_apply, norm_div, norm_one,
      ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    norm_num
    change (((n : ℝ) + 2) ^ (3 / 2 : ℝ))⁻¹ = ((n : ℝ) + 1 + 1) ^ (-3 / 2 : ℝ)
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
  unfold Z
  rw [← summable_Z.sum_add_tsum_nat_add 2]
  have hsmall : (∑ n ∈ range 2, ‖LSeries.term 1 ((3 : ℂ) / 2) n‖) = 1 := by
    simp [Finset.sum_range_succ, LSeries.term]
  rw [hsmall]
  linarith

/-- The denominator in Iwaniec's real strip dominates the coefficient from
the primitive conductor and the bounded zeta remainder. Iwaniec 1974,
page 97, before Theorem 2. -/
theorem real_conductor_log_comparison_t939 {q : ℕ} (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : ∀ a, (χ a).im = 0) :
    1000 * Real.log (Bt χ.conductor 0) + 3 ≤ thetaInv q 0 / 6 := by
  let l := Real.log ((q : ℝ) * 3)
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : 2 ≤ l := by
    have h9 : (9 : ℝ) ≤ (q : ℝ) * 3 := by linarith
    have h := Real.log_le_log (by norm_num) h9
    have hp : (2 : ℝ) < Real.log 9 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hE := Real.exp_one_lt_d9
      have hE0 := Real.exp_pos 1
      have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [hE, hE0, he]
    dsimp [l]
    linarith
  have hl2 : 1 ≤ Real.log (2 * l) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (2 : ℕ))
      (by norm_num1; linarith : (2 : ℝ) ^ (2 : ℕ) ≤ 2 * l)
    rw [Real.log_pow] at h
    norm_num1 at h
    linarith only [h, Real.log_two_gt_d9]
  have hpow : 1 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith) hl2) (by norm_num)
  have hrad0 : 1 ≤ rad q := by
    rw [rad, ← Nat.radical_eq_prod_primeFactors]
    exact Nat.radical_pos q
  have hrad' : (1 : ℝ) ≤ rad q := by exact_mod_cast hrad0
  have hradlog : 0 ≤ Real.log (rad q : ℝ) := Real.log_nonneg hrad'
  have hrad : oddRad q ≤ rad q := by
    unfold oddRad rad
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
  have hcond := (real_dirichlet_conductor_le_eight_oddRad_t939 (by omega : 1 ≤ q) χ hχ).trans
    (Nat.mul_le_mul_left 8 hrad)
  have hcond' : (χ.conductor : ℝ) ≤ 8 * (rad q : ℝ) := by exact_mod_cast hcond
  have hB : Bt χ.conductor 0 ≤ 144 * (rad q : ℝ) := by
    unfold Bt
    simp only [abs_zero, zero_add]
    have hz := dirichlet_Z_le_three_t939
    have h := mul_le_mul hcond' hz Z_pos.le (by positivity : 0 ≤ (8 : ℝ) * ↑(rad q))
    nlinarith only [h]
  let : NeZero q := ⟨by omega⟩
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlogB := Real.log_le_log (lt_trans zero_lt_one (one_lt_Bt 0 : 1 < Bt χ.conductor 0)) hB
  rw [Real.log_mul (by norm_num) (by positivity : (rad q : ℝ) ≠ 0)] at hlogB
  have hlog144 : Real.log 144 ≤ 6 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 144)
      (by norm_num : (144 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow] at h
    norm_num1 at h
    linarith only [h, Real.log_two_lt_d9]
  have hθ : thetaInv q 0 = 40000 * (Real.log (rad q) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) := by
    norm_num [thetaInv, l]
  rw [hθ]
  linarith only [hlogB, hlog144, hradlog, hpow]

/-- A real zero is simple when the reciprocal of six times its distance
from one dominates the explicit log derivative allowance. Iwaniec 1974,
page 97, Theorem 2. -/
theorem real_LFunction_deriv_ne_zero_of_log_comparison_t939 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {β : ℝ}
    (hβ₀ : 3 / 4 ≤ β) (hβ₁ : β < 1) (hzero : χ.LFunction (β : ℂ) = 0)
    (hwidth : 1000 * Real.log (Bt q 0) + 3 < 1 / (6 * (1 - β))) :
    deriv χ.LFunction (β : ℂ) ≠ 0 := by
  intro hderiv
  let η := 1 - β
  let d := 2 * η
  let r : ℂ := (β : ℂ) - 3 / 2
  let f := fShift χ 0
  let w (ρ : ℂ) := (analyticOrderNatAt f ρ : ℂ) / ((d : ℂ) - 1 / 2 - ρ)
  have hη : 0 < η := by dsimp [η]; linarith
  have hd : d ∈ Set.Ioo 0 1 := by
    constructor <;> dsimp [d, η] <;> linarith
  have hshift : f = fun s ↦ χ.LFunction (s + 3 / 2) := by
    funext s
    simp [f, fShift]
  have hradd : r + 3 / 2 = (β : ℂ) := by dsimp [r]; ring
  have hrz : f r = 0 := by
    simpa only [hshift, hradd] using hzero
  have hrd : deriv f r = 0 := by
    rw [hshift, deriv_comp_add_const, hradd]
    exact hderiv
  have hrmem : r ∈ Tset hχ 0 := by
    refine mem_Tset.mpr ⟨?_, hrz⟩
    have hr' : r = ((β - 3 / 2 : ℝ) : ℂ) := by dsimp [r]; push_cast; norm_num
    rw [hr', Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hfin : analyticOrderAt f r ≠ ⊤ := by
    intro hf
    have h := one_le_order hχ 0 hrz
    change 1 ≤ analyticOrderNatAt f r at h
    simp [analyticOrderNatAt, hf] at h
  have hord : 2 ≤ analyticOrderNatAt f r := by
    have hf : AnalyticAt ℂ f r := fShift_analyticAt hχ 0 r
    have h2 : ((2 : ℕ) : ENat) ≤ analyticOrderAt f r := by
      refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr ?_
      intro i hi
      interval_cases i
      · simpa using hrz
      · simpa using hrd
    rw [← Nat.cast_analyticOrderNatAt hfin] at h2
    exact_mod_cast h2
  have hw0 (ρ : ℂ) (hρ : ρ ∈ Tset hχ 0) : 0 ≤ (w ρ).re := by
    have hρ' := re_lt_of_mem_Tset hρ
    refine re_natCast_div_nonneg _ ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re]
    linarith only [hρ', hd.1]
  have hsingle : (w r).re ≤ (∑ ρ ∈ Tset hχ 0, w ρ).re := by
    rw [Complex.re_sum]
    exact Finset.single_le_sum (fun ρ hρ => hw0 ρ hρ) hrmem
  have hw : (w r).re = (analyticOrderNatAt f r : ℝ) / (3 * η) := by
    have hh : (d : ℂ) - 1 / 2 - r = ((3 * η : ℝ) : ℂ) := by
      dsimp [r, d, η]
      push_cast
      ring
    dsimp only [w]
    rw [hh, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hbig : 2 / (3 * η) ≤ (∑ ρ ∈ Tset hχ 0, w ρ).re := by
    rw [hw] at hsingle
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hord) (by positivity)).trans hsingle
  have hsum := dirichlet_shift_logderiv_with_sum_t939 χ hχ 0 hd
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hsum
  have hpos := zeta_plus_L_nonneg χ (show 1 < 1 + d by linarith [hd.1])
  have hs : 1 < ((1 + d : ℝ) : ℂ).re := by simp [hd.1]
  rw [← neg_logDeriv_eq_LSeries χ hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hpos
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + (d : ℂ) := by push_cast; simp
  rw [hcast, neg_div_re_eq, neg_div_re_eq] at hpos
  have hzeta := neg_riemannZeta_logDeriv_re_le_t939 hd.1 hd.2.le
  have hlim : (∑ ρ ∈ Tset hχ 0, w ρ).re ≤ 1000 * Real.log (Bt q 0) + (1 / d + 3) := by
    change -(deriv χ.LFunction (1 + d) / χ.LFunction (1 + d)).re ≤
      1000 * Real.log (Bt q 0) - (∑ ρ ∈ Tset hχ 0, w ρ).re at hsum
    linarith only [hsum, hpos, hzeta]
  have he : (2 : ℝ) / (3 * η) - 1 / d = 1 / (6 * η) := by
    dsimp [d]
    field_simp
    ring
  change 1000 * Real.log (Bt q 0) + 3 < 1 / (6 * η) at hwidth
  linarith only [hbig, hlim, he, hwidth]

/-- A real zero of a real nonprincipal character in Iwaniec's region is
simple. The primitive conductor controls the logarithmic derivative
constant, and the inducing Euler factors are nonzero at the zero.
Iwaniec 1974, page 97, Theorem 2. -/
theorem real_exceptional_zero_deriv_ne_zero_t939 {q : ℕ} (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hχ : χ ≠ 1)
    (hreal : ∀ a, (χ a).im = 0) (him : ρ.im = 0)
    (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    deriv (Lfun χ) ρ ≠ 0 := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let β := ρ.re
  let ψ := χ.primitiveCharacter
  let E (s : ℂ) := ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))
  have hρ : ρ = (β : ℂ) := by
    apply Complex.ext <;> simp [β, him]
  have hl : Lfun χ = χ.LFunction := by
    funext s
    simp [Lfun, hq0]
  have hz : χ.LFunction (β : ℂ) = 0 := by simpa only [hl, hρ] using hzero
  have hβ₁ : β < 1 := by
    by_contra! hh
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by simpa only [Complex.ofReal_re] using hh) hz
  have hc := real_conductor_log_comparison_t939 hq χ hreal
  have hb := one_le_log_Bt (N := χ.conductor) 0
  have hθ4 : 4 ≤ thetaInv q 0 := by linarith only [hc, hb]
  have hθ : 0 < thetaInv q 0 := by linarith
  have hgap : 1 - β < 1 / thetaInv q 0 := by
    rw [him] at hre
    dsimp [β]
    linarith only [hre]
  have hβ₀ : 3 / 4 ≤ β := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hθ4
    linarith only [hgap, hh]
  have hβ0 : 0 < β := by linarith only [hβ₀]
  have hwidth : 1000 * Real.log (Bt χ.conductor 0) + 3 < 1 / (6 * (1 - β)) := by
    refine hc.trans_lt ?_
    rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hβ₁])]
    have hh := (lt_div_iff₀ hθ).mp hgap
    nlinarith only [hh]
  have hchange : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ :=
    χ.changeLevel_primitiveCharacter
  have hψ : ψ ≠ 1 := by
    intro h
    rw [h, map_one] at hchange
    exact hχ hchange.symm
  have he (s : ℂ) : χ.LFunction s = ψ.LFunction s * E s := by
    calc
      _ = (DirichletCharacter.changeLevel χ.conductor_dvd_level ψ).LFunction s :=
        congrArg (fun ξ : DirichletCharacter ℂ q => ξ.LFunction s) hchange.symm
      _ = _ := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inl hψ)
  have hE : E (β : ℂ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    intro hz'
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hnorm : ‖(p : ℂ) ^ (-(β : ℂ))‖ = (p : ℝ) ^ (-β) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp'.pos)]
      simp
    have hsmall : (p : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp'.one_lt) (by linarith)
    have hh := congrArg norm (sub_eq_zero.mp hz').symm
    rw [norm_mul, hnorm, norm_one] at hh
    exact hsmall.not_ge (hh ▸ mul_le_of_le_one_left (by positivity) (ψ.norm_le_one p))
  have hpz : ψ.LFunction (β : ℂ) = 0 := by
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_right hE
  have hpd : deriv ψ.LFunction (β : ℂ) ≠ 0 :=
    real_LFunction_deriv_ne_zero_of_log_comparison_t939 ψ hψ hβ₀ hβ₁ hpz hwidth
  have hEd : DifferentiableAt ℂ E (β : ℂ) := by
    refine DifferentiableAt.fun_finsetProd fun p hp => ?_
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    fun_prop
  rw [hl, hρ, funext he, deriv_fun_mul (ψ.differentiable_LFunction hψ _)
    hEd, hpz, zero_mul, add_zero]
  exact mul_ne_zero hpd hE

end LeanLab.LPZ2007.IwaniecFaithful
