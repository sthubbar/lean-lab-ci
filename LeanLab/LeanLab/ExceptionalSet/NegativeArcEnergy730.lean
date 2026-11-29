import LeanLab.ExceptionalSet.TotientPower730
import LeanLab.ExceptionalSet.Decomp522a
import LeanLab.ExceptionalSet.PintzAlthofer2026Sup

/-!
The negative Fourier energy of each translated arc sum.
Pintz and Althöfer 2026 page 8 display 4.14.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative

open Real Finset MeasureTheory Filter Topology
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta
open LeanLab.ExceptionalSet.PintzAlthofer2026Model

set_option maxHeartbeats 800000 in
private theorem arc_side_decay {X B n s : ℝ} (hX : 0 < X) (hB : 0 < B) (hn : n ≠ 0)
    (hs : |s| = 1) :
    ‖∫ β in Set.Ioi B, mInt X n (s * β)‖ ≤ (1 + 2 * π) / (|n| * B ^ 2) := by
  let c : ℂ := ((2 * π * s : ℝ) : ℂ) * Complex.I
  let d : ℂ := ((-2 * π * n * s : ℝ) : ℂ) * Complex.I
  let z : ℝ → ℂ := fun β => ((1 / X : ℝ) : ℂ) - c * β
  let P : ℝ → ℂ := fun β => ((z β) ^ 2)⁻¹
  let P' : ℝ → ℂ := fun β => 2 * c / (z β) ^ 3
  let E : ℝ → ℂ := fun β => Complex.exp (d * β)
  let G : ℝ → ℂ := fun β => E β / d
  have hpi : 0 < π := Real.pi_pos
  have hzne : ∀ β, z β ≠ 0 := by
    intro β
    convert den_ne hX (s * β) using 1
    dsimp [z, c]
    push_cast
    ring_nf
  have hd : ‖d‖ = 2 * π * |n| := by
    dsimp [d]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [show -2 * π * n * s = -(2 * π * n * s) by ring, abs_neg]
    rw [abs_mul (2 * π * n), hs, mul_one, abs_mul (2 * π), abs_of_pos (by positivity)]
  have hdpos : 0 < ‖d‖ := by rw [hd]; exact mul_pos (by positivity) (abs_pos.mpr hn)
  have hdne : d ≠ 0 := norm_pos_iff.mp hdpos
  have hc : ‖c‖ = 2 * π := by
    dsimp [c]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul (2 * π), abs_of_pos (by positivity), hs, mul_one]
  have hE : ∀ β, ‖E β‖ = 1 := by
    intro β
    change ‖Complex.exp (d * β)‖ = 1
    rw [show d * (β : ℂ) = (((-2 * π * n * (s * β) : ℝ)) : ℂ) * Complex.I by
      dsimp [d]; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hG : ∀ β, ‖G β‖ = 1 / ‖d‖ := by intro β; simp only [G, norm_div, hE]
  have hzderiv : ∀ β, HasDerivAt z (-c) β := by
    intro β
    convert (hasDerivAt_const β ((1 / X : ℝ) : ℂ)).sub
      (((hasDerivAt_id β).ofReal_comp).const_mul c) using 1
    · funext t; simp [z]
    · simp
  have hpderiv : ∀ β, HasDerivAt P (P' β) β := by
    intro β
    convert ((hzderiv β).pow 2).inv (pow_ne_zero 2 (hzne β)) using 1
    dsimp [P']
    field_simp [hzne β]
  have hederiv : ∀ β, HasDerivAt E (E β * d) β := by
    intro β
    simpa [E, mul_comm] using (((hasDerivAt_id β).ofReal_comp).const_mul d).cexp
  have hgderiv : ∀ β, HasDerivAt G (E β) β := by
    intro β
    simpa [G, hdne] using (hederiv β).div_const d
  have hEcont : Continuous E := by dsimp [E]; fun_prop
  have hGcont : Continuous G := hEcont.div_const d
  have hzcont : Continuous z := by dsimp [z]; fun_prop
  have hpcont : Continuous P := (hzcont.pow 2).inv₀ (fun β => pow_ne_zero 2 (hzne β))
  have hp'cont : Continuous P' := continuous_const.div (hzcont.pow 3) (fun β => pow_ne_zero 3 (hzne β))
  have hmatch : P * E = fun β => mInt X n (s * β) := by
    funext β
    dsimp [P, E, z, c, d, mInt, Pi.mul_apply]
    push_cast
    rw [mul_comm, one_div]
    congr 2 <;> ring
  have hzlower (β : ℝ) (hβ : 0 < β) : β ≤ ‖z β‖ := by
    have him : (z β).im = -(2 * π * s) * β := by simp [z, c, Complex.mul_im]
    calc
      β ≤ (2 * π) * β := le_mul_of_one_le_left hβ.le (by linarith only [Real.pi_gt_three])
      _ = |(z β).im| := by rw [him, abs_mul, abs_neg, abs_mul (2 * π), hs, mul_one,
        abs_of_pos (by positivity), abs_of_pos hβ]
      _ ≤ _ := Complex.abs_im_le_norm _
  have hPnorm (β : ℝ) (hβ : 0 < β) : ‖P β‖ ≤ β ^ (-2 : ℝ) := by
    rw [show P β = ((z β) ^ 2)⁻¹ by rfl, norm_inv, norm_pow, Real.rpow_neg hβ.le, Real.rpow_two]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < β ^ 2)
      (pow_le_pow_left₀ hβ.le (hzlower β hβ) 2)
  have hP'norm (β : ℝ) (hβ : 0 < β) : ‖P' β‖ ≤ (4 * π) * β ^ (-3 : ℝ) := by
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [show P' β = 2 * c / (z β) ^ 3 by rfl, norm_div, norm_mul, htwo, hc, norm_pow,
      Real.rpow_neg hβ.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv]
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (2 * π)) (by positivity : 0 < β ^ 3)
      (pow_le_pow_left₀ hβ.le (hzlower β hβ) 3)
    simpa only [show 2 * (2 * π) = 4 * π by ring] using h
  have hPEnorm (β : ℝ) (hβ : B < β) : ‖(P * E) β‖ ≤ β ^ (-2 : ℝ) := by
    simp only [Pi.mul_apply, norm_mul, hE, mul_one]
    exact hPnorm β (hB.trans hβ)
  have hP'Gnorm (β : ℝ) (hβ : B < β) : ‖(P' * G) β‖ ≤ (4 * π / ‖d‖) * β ^ (-3 : ℝ) := by
    simp only [Pi.mul_apply, norm_mul, hG]
    exact (mul_le_mul_of_nonneg_right (hP'norm β (hB.trans hβ)) (by positivity)).trans_eq (by ring)
  have hI₁ : IntegrableOn (P * E) (Set.Ioi B) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hB)
      (hpcont.mul hEcont).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hPEnorm)
  have hI₂maj : IntegrableOn (fun β : ℝ => (4 * π / ‖d‖) * β ^ (-3 : ℝ)) (Set.Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (show (-3 : ℝ) < -1 by norm_num) hB).const_mul _
  have hI₂ : IntegrableOn (P' * G) (Set.Ioi B) :=
    Integrable.mono' hI₂maj (hp'cont.mul hGcont).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hP'Gnorm))
  have hlim : Tendsto (P * G) atTop (𝓝 0) := by
    have hbound : Tendsto (fun x : ℝ => (1 / ‖d‖) * x ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 : ℝ))).const_mul (1 / ‖d‖)
    apply squeeze_zero_norm' _ hbound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.mul_apply, norm_mul, hG]
    exact (mul_le_mul_of_nonneg_right (hPnorm β hβ) (by positivity)).trans_eq (mul_comm ..)
  have hpart := integral_Ioi_mul_deriv_eq_deriv_mul
    (a := B) (u := P) (v := G) (u' := P') (v' := E)
    (fun β _ => hpderiv β) (fun β _ => hgderiv β) hI₁ hI₂
    (hpcont.mul hGcont).continuousAt.continuousWithinAt hlim
  simp only [zero_sub, Pi.mul_apply] at hpart
  rw [← hmatch]
  change ‖∫ β in Set.Ioi B, P β * E β‖ ≤ _
  rw [hpart]
  have hpoint : ‖P B * G B‖ ≤ (B ^ 2)⁻¹ / ‖d‖ := by
    rw [norm_mul, hG]
    have h := mul_le_mul_of_nonneg_right (hPnorm B hB) (by positivity : 0 ≤ (‖d‖)⁻¹)
    simpa only [Real.rpow_neg hB.le, Real.rpow_two, div_eq_mul_inv, one_mul] using h
  have htail : ‖∫ β in Set.Ioi B, P' β * G β‖ ≤ (2 * π / ‖d‖) * (B ^ 2)⁻¹ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ β in Set.Ioi B, (4 * π / ‖d‖) * β ^ (-3 : ℝ) :=
        setIntegral_mono_on hI₂.norm hI₂maj measurableSet_Ioi hP'Gnorm
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hB]
        have hpow : B ^ (-3 + 1 : ℝ) = (B ^ 2)⁻¹ := by
          rw [show (-3 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hB.le, Real.rpow_two]
        rw [hpow]
        ring
  have hN : |n| ≤ ‖d‖ := by
    rw [hd]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.pi_gt_three])
  calc
    _ ≤ ‖P B * G B‖ + ‖∫ β in Set.Ioi B, P' β * G β‖ := by
      simpa only [norm_neg] using norm_sub_le (-(P B * G B)) (∫ β in Set.Ioi B, P' β * G β)
    _ ≤ (B ^ 2)⁻¹ / ‖d‖ + (2 * π / ‖d‖) * (B ^ 2)⁻¹ := add_le_add hpoint htail
    _ = ((1 + 2 * π) / B ^ 2) / ‖d‖ := by ring
    _ ≤ ((1 + 2 * π) / B ^ 2) / |n| := div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hn) hN
    _ = _ := by rw [div_div, mul_comm (B ^ 2)]

private theorem negative_cut_decay {X B n : ℝ} (hX : 0 < X) (hB : 0 < B) (hn : n < 0) :
    ‖∫ β in Set.Ioc (-B) B, mInt X n β‖ ≤ (2 + 4 * π) / B ∧
      ‖∫ β in Set.Ioc (-B) B, mInt X n β‖ ≤ (2 + 4 * π) / (|n| * B ^ 2) := by
  have hzero : (∫ β, mInt X n β) = 0 := by
    simpa only [mInt] using beta_integral_nonpos hX hn.le
  constructor
  · have h := tail_bound hX hB n
    rw [hzero, zero_sub, norm_neg] at h
    refine h.trans ?_
    have hpi : (1 : ℝ) ≤ 2 * π ^ 2 := by nlinarith only [Real.pi_gt_three]
    calc
      _ ≤ 1 / B := div_le_div_of_nonneg_left (by norm_num) hB (by simpa using mul_le_mul_of_nonneg_right hpi hB.le)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [Real.pi_pos]) hB.le
  · let f := mInt X n
    have hf : Integrable f := integrable_mInt hX n
    have heq : (∫ β in Set.Ioc (-B) B, f β) = -(∫ β in (Set.Ioc (-B) B)ᶜ, f β) := by
      have h := integral_add_compl (measurableSet_Ioc (a := -B) (b := B)) hf
      change (∫ β, f β) = 0 at hzero
      rw [hzero] at h
      exact eq_neg_of_add_eq_zero_left h
    change ‖∫ β in Set.Ioc (-B) B, f β‖ ≤ _
    rw [heq, norm_neg, Set.compl_Ioc, setIntegral_union _ measurableSet_Ioi hf.integrableOn hf.integrableOn]
    · have hp := arc_side_decay hX hB hn.ne (s := 1) (by norm_num)
      simp only [one_mul] at hp
      have hm := arc_side_decay hX hB hn.ne (s := -1) (by norm_num)
      simp only [neg_one_mul] at hm
      rw [integral_comp_neg_Ioi] at hm
      have hsum := (norm_add_le _ _).trans (add_le_add hm hp)
      refine hsum.trans_eq ?_
      ring
    · exact Set.disjoint_left.2 fun x h₁ h₂ => by simp only [Set.mem_Iic, Set.mem_Ioi] at h₁ h₂; linarith

open AddCircle

private theorem fourierCoeff_hArc_int (X δ : ℝ) (hδ : δ ≤ 1 / 2) (n : ℤ) :
    fourierCoeff (hArc X δ) n = ∫ β in Set.Ioc (-δ) δ, mInt X (n : ℝ) β := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(1 / 2))]
  have hcongr : ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1),
      fourier (-n) (x : AddCircle (1 : ℝ)) • hArc X δ x =
      ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1),
        Set.indicator (Set.Ioc (-δ) δ) (mInt X (n : ℝ)) x := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    unfold hArc
    rw [AddCircle.liftIoc_coe_apply hx, smul_eq_mul]
    unfold gArc
    by_cases h : x ∈ Set.Ioc (-δ) δ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, fourier_coe_apply]
      unfold mInt prof
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [hcongr, intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioc]
  have hsub : Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) ∩ Set.Ioc (-δ) δ = Set.Ioc (-δ) δ := by
    apply Set.inter_eq_right.2
    intro x hx
    simp only [Set.mem_Ioc] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  rw [hsub]
  simp

private theorem translated_arc_coefficient {X : ℝ} (hX : 0 < X) (δ : ℝ) (q : ℕ) (n : ℤ) :
    fourierCoeff (fun z : AddCircle (1 : ℝ) =>
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        hArc X δ (z - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) n =
      (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        fourier (-n) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) * fourierCoeff (hArc X δ) n := by
  let g : ℕ → AddCircle (1 : ℝ) → ℂ := fun a z => hArc X δ (z - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))
  change fourierCoeff (fun z => ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), g a z) n = _
  simp_rw [← Finset.sum_apply (g := g)]
  rw [fourierCoeff.sum _ g (fun a _ => (memLp_translate (memLp_hArc hX δ) _).integrable one_le_two),
    Finset.sum_apply, sum_mul]
  exact sum_congr rfl (fun a _ => fourierCoeff_translate _ _ _)



open Finset Complex Real AddCircle

private theorem conj_standard_char {q : ℕ} [NeZero q] (z : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have h : ((z.val : ℤ) : ZMod q) = z := by exact_mod_cast ZMod.natCast_zmod_val z
  rw [← h, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Complex.conj_natCast, Int.cast_neg]
  ring

private theorem standard_char_square_sum {q : ℕ} [NeZero q] (R : Finset (ZMod q)) :
    (∑ j : ZMod q, ‖∑ a ∈ R, ZMod.stdAddChar (a * j)‖ ^ 2) = (q : ℝ) * R.card := by
  have hort (a b : ZMod q) :
      (∑ j : ZMod q, ZMod.stdAddChar ((a - b) * j)) = if a = b then (q : ℂ) else 0 := by
    by_cases hab : a = b
    · subst b; simp [ZMod.card]
    · rw [ite_eq_right hab]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr hab))
  have hrow (j : ZMod q) :
      ((‖∑ a ∈ R, ZMod.stdAddChar (a * j)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ R, ∑ b ∈ R, ZMod.stdAddChar ((a - b) * j) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [conj_standard_char, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [hrow]
  rw [sum_comm]
  calc
    _ = ∑ a ∈ R, ∑ b ∈ R, ∑ j : ZMod q, ZMod.stdAddChar ((a - b) * j) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [hort]
      have hterm : ∀ a ∈ R, (∑ b ∈ R, if a = b then (q : ℂ) else 0) = q := by
        intro a ha
        rw [sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hh; exact (hh ha).elim
      rw [sum_congr rfl hterm]
      simp [mul_comm]

private theorem standard_char_eq_fourier {q : ℕ} [NeZero q] (a j : ℕ) :
    fourier (j : ℤ) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      ZMod.stdAddChar ((a : ZMod q) * (j : ZMod q)) := by
  have hcast : (a : ZMod q) * (j : ZMod q) = (((a : ℤ) * (j : ℤ) : ℤ) : ZMod q) := by push_cast; rfl
  rw [hcast, ZMod.stdAddChar_coe, fourier_coe_apply]
  congr 1
  push_cast
  ring

private noncomputable def arcNumerator (q j : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), fourier (j : ℤ) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))

private theorem numerator_block_energy (q k : ℕ) (hq : 0 < q) :
    (∑ j ∈ Ico (k * q) (k * q + q), ‖arcNumerator q j‖ ^ 2) ≤ (q : ℝ) ^ 2 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let R := (range q).filter (fun a => Nat.Coprime a q)
  let R' := R.image (fun a : ℕ => (a : ZMod q))
  have hinj : ∀ a ∈ R, ∀ b ∈ R, (a : ZMod q) = (b : ZMod q) → a = b := by
    intro a ha b hb hab
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have h := congrArg ZMod.val hab
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using h
  have hformula (j : ℕ) : arcNumerator q (k * q + j) = ∑ a ∈ R', ZMod.stdAddChar (a * (j : ZMod q)) := by
    rw [show arcNumerator q (k * q + j) = ∑ a ∈ R, fourier ((k * q + j : ℕ) : ℤ)
        (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) by rfl]
    rw [sum_image hinj]
    refine sum_congr rfl fun a _ => ?_
    rw [standard_char_eq_fourier]
    simp
  have hval : (univ : Finset (ZMod q)).image ZMod.val = range q := by
    ext n
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ZMod.val_lt j
    · intro hn
      exact ⟨(n : ZMod q), by simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hn]⟩
  calc
    _ = ∑ j ∈ range q, ‖∑ a ∈ R', ZMod.stdAddChar (a * (j : ZMod q))‖ ^ 2 := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine sum_congr rfl fun j _ => ?_
      rw [hformula]
    _ = ∑ j : ZMod q, ‖∑ a ∈ R', ZMod.stdAddChar (a * j)‖ ^ 2 := by
      rw [← hval, sum_image (fun a _ b _ hab => ZMod.val_injective q hab)]
      simp only [ZMod.natCast_zmod_val]
    _ = (q : ℝ) * R'.card := standard_char_square_sum _
    _ ≤ _ := by
      rw [pow_two]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact_mod_cast (card_le_univ R').trans_eq (ZMod.card q)


private noncomputable def arcSum (X B : ℝ) (q : ℕ) (z : AddCircle (1 : ℝ)) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    hArc X B (z - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))

set_option maxHeartbeats 1000000 in
private theorem negative_arc_finite_sum {X B : ℝ} (hX : 0 < X) (hB : 0 < B) (hBand : B ≤ 1 / 2)
    {q : ℕ} (hq : 0 < q) (hscale : (q : ℝ) * B ≤ 1) (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j) :
    (∑ j ∈ S, ‖fourierCoeff (arcSum X B q) (-(j : ℤ))‖ ^ 2) ≤ 4 * (2 + 4 * π) ^ 2 * q / B ^ 3 := by
  let L := 2 + 4 * π
  let a := L ^ 2 / B ^ 2
  let b := L ^ 2 / ((q : ℝ) ^ 2 * B ^ 4)
  let R := 1 / ((q : ℝ) * B)
  let K := Nat.ceil R
  let W : ℕ → ℝ := fun k => if k ≤ K then a else b * ((k : ℝ) ^ 2)⁻¹
  let f : ℕ → ℝ := fun j => ‖fourierCoeff (arcSum X B q) (-(j : ℤ))‖ ^ 2
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hR1 : 1 ≤ R := by dsimp [R]; rw [le_div_iff₀ (by positivity), one_mul]; exact hscale
  have hR0 : 0 < R := by linarith
  have hK1 : 1 ≤ K := Nat.one_le_ceil_iff.mpr hR0
  have hRK : R ≤ (K : ℝ) := Nat.le_ceil _
  have hKR : (K : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0.le
  let T := S.image (fun j => j / q)
  have hmap : ∀ j ∈ S, j / q ∈ T := fun j hj => mem_image_of_mem _ hj
  have hL : 0 < L := by dsimp [L]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hnW : ∀ k, 0 ≤ W k := by intro k; dsimp [W]; split_ifs <;> positivity
  have hblock (k : ℕ) : (∑ j ∈ S.filter (fun j => j / q = k), f j) ≤ (q : ℝ) ^ 2 * W k := by
    have hsubset : S.filter (fun j => j / q = k) ⊆ Ico (k * q) (k * q + q) := by
      intro j hj
      have hjk := (mem_filter.mp hj).2
      have hdiv := Nat.mod_add_div j q
      have hm := Nat.mod_lt j hq
      rw [hjk, mul_comm q k] at hdiv
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hterm (j : ℕ) (hj : j ∈ S.filter (fun j => j / q = k)) :
        f j ≤ ‖arcNumerator q j‖ ^ 2 * W k := by
      have hj0 := hS j (mem_filter.mp hj).1
      have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
      have hneg : (-((j : ℤ)) : ℝ) < 0 := by push_cast; linarith
      have hc := negative_cut_decay hX hB hneg
      have heq : fourierCoeff (arcSum X B q) (-(j : ℤ)) =
          arcNumerator q j * ∫ β in Set.Ioc (-B) B, mInt X (-(j : ℝ)) β := by
        unfold arcSum
        rw [translated_arc_coefficient hX, neg_neg, fourierCoeff_hArc_int X B hBand]
        simp [arcNumerator]
      rw [show f j = ‖fourierCoeff (arcSum X B q) (-(j : ℤ))‖ ^ 2 by rfl, heq, norm_mul, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      dsimp [W]
      split_ifs with hk
      · calc
          _ ≤ (L / B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Int.cast_neg, Int.cast_natCast] using hc.1) 2
          _ = a := by rw [div_pow]
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hjk := (mem_Ico.mp (hsubset hj)).1
        have hkj : (k : ℝ) * q ≤ j := by exact_mod_cast hjk
        have hbnd : ‖∫ β in Set.Ioc (-B) B, mInt X (-(j : ℝ)) β‖ ≤ L / ((k : ℝ) * q * B ^ 2) := by
          have he := hc.2
          simp only [Int.cast_natCast, abs_neg, abs_of_pos hjr] at he
          exact he.trans (div_le_div_of_nonneg_left hL.le (by positivity) (mul_le_mul_of_nonneg_right hkj (by positivity)))
        calc
          _ ≤ (L / ((k : ℝ) * q * B ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbnd 2
          _ = _ := by dsimp [b]; field_simp
    calc
      _ ≤ ∑ j ∈ S.filter (fun j => j / q = k), ‖arcNumerator q j‖ ^ 2 * W k := sum_le_sum hterm
      _ ≤ ∑ j ∈ Ico (k * q) (k * q + q), ‖arcNumerator q j‖ ^ 2 * W k :=
        sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => mul_nonneg (sq_nonneg _) (hnW k))
      _ = (∑ j ∈ Ico (k * q) (k * q + q), ‖arcNumerator q j‖ ^ 2) * W k := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (numerator_block_energy q k hq) (hnW k)
  have hW : (∑ k ∈ T, W k) ≤ 4 * L ^ 2 / ((q : ℝ) * B ^ 3) := by
    let T₁ := T.filter (fun k => k ≤ K)
    let T₂ := T.filter (fun k => ¬ k ≤ K)
    have hl₁ : (∑ k ∈ T₁, W k) = (T₁.card : ℝ) * a := by
      rw [sum_congr rfl (fun k hk => ite_eq_left (mem_filter.mp hk).2), sum_const, nsmul_eq_mul]
    have hl₂ : (∑ k ∈ T₂, W k) = b * ∑ k ∈ T₂, ((k : ℝ) ^ 2)⁻¹ := by
      rw [sum_congr rfl (fun k hk => ite_eq_right (mem_filter.mp hk).2), mul_sum]
    have hc : (T₁.card : ℝ) ≤ 3 * R := by
      have hsub : T₁ ⊆ range (K + 1) := fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
      have hnat : T₁.card ≤ K + 1 := by simpa using card_le_card hsub
      have hreal : (T₁.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hnat
      linarith only [hreal, hKR, hR1]
    have htail : (∑ k ∈ T₂, ((k : ℝ) ^ 2)⁻¹) ≤ (q : ℝ) * B := by
      let N := max K (T₂.sup id)
      have hsub : T₂ ⊆ Ioc K N := by
        intro k hk
        exact mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hk).2,
          (Finset.le_sup (f := id) hk).trans (le_max_right _ _)⟩
      calc
        _ ≤ ∑ k ∈ Ioc K N, ((k : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (K : ℝ)⁻¹ - (N : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) (le_max_left _ _)
        _ ≤ (K : ℝ)⁻¹ := sub_le_self _ (by positivity)
        _ ≤ R⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hR0 hRK
        _ = _ := by simp [R]
    calc
      _ = (∑ k ∈ T₁, W k) + ∑ k ∈ T₂, W k := (sum_filter_add_sum_filter_not T _ W).symm
      _ ≤ (3 * R) * a + b * ((q : ℝ) * B) := by
        rw [hl₁, hl₂]
        exact add_le_add (mul_le_mul_of_nonneg_right hc ha) (mul_le_mul_of_nonneg_left htail hb)
      _ = _ := by dsimp [R, a, b]; field_simp; ring
  change (∑ j ∈ S, f j) ≤ _
  calc
    _ = ∑ k ∈ T, ∑ j ∈ S.filter (fun j => j / q = k), f j := (sum_fiberwise_of_maps_to hmap f).symm
    _ ≤ ∑ k ∈ T, (q : ℝ) ^ 2 * W k := sum_le_sum fun k _ => hblock k
    _ = (q : ℝ) ^ 2 * ∑ k ∈ T, W k := (mul_sum ..).symm
    _ ≤ (q : ℝ) ^ 2 * (4 * L ^ 2 / ((q : ℝ) * B ^ 3)) := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 1000000 in
/-- Pintz and Althöfer page 8 display 4.14. The negative frequencies of the cut arc sum
are controlled by the omitted integrals and the finite Ramanujan square average. -/
theorem negative_arc_energy :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 1 ≤ X → ∀ q : ℕ, 1 ≤ q → q ≤ Nat.sqrt X →
      (∑' n : ℤ, if n < 0 then
        ‖fourierCoeff (fun z : AddCircle (1 : ℝ) =>
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            hArc X ((Nat.sqrt X : ℝ) / (q * X))
              (z - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) n‖ ^ 2
        else 0)
        ≤ K * (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) := by
  let L := 2 + 4 * π
  let Csmall := ∑ Y ∈ Icc (1 : ℕ) 3,
    ∑' n : ℤ, if n < 0 then ‖fourierCoeff (arcSum Y ((Y.sqrt : ℝ) / Y) 1) n‖ ^ 2 else 0
  have hcsmall : 0 ≤ Csmall := by
    dsimp [Csmall]
    exact sum_nonneg fun Y _ => tsum_nonneg fun n => by split_ifs <;> positivity
  refine ⟨Csmall + 32 * L ^ 2, by positivity, fun X hX q hq hqX => ?_⟩
  let Q := Nat.sqrt X
  let B := (Q : ℝ) / ((q : ℝ) * X)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  change (∑' n : ℤ, if n < 0 then ‖fourierCoeff (arcSum X B q) n‖ ^ 2 else 0) ≤ _
  by_cases hX4 : 4 ≤ X
  · obtain ⟨hQ2, hQX, h2Q, hQfour⟩ := LeanLab.ExceptionalSet.BG2026.Decomp522a.sqrt_cutoff_bounds X hX4
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hQL : (Q : ℝ) ≤ X := by exact_mod_cast hQX
    have hQ2R : (2 : ℝ) * Q ≤ X := by exact_mod_cast h2Q
    have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hB0 : 0 < B := by dsimp [B]; positivity
    have hBhalf : B ≤ 1 / 2 := by
      dsimp [B]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [mul_comm (Q : ℝ) 2, one_mul]
      exact hQ2R.trans (le_mul_of_one_le_left hX0.le hq1R)
    have hscale : (q : ℝ) * B ≤ 1 := by
      calc (q : ℝ) * B = (Q : ℝ) / (X : ℝ) := by dsimp [B]; field_simp
        _ ≤ 1 := (div_le_one hX0).mpr hQL
    have hXdiv : (X : ℝ) / (Q : ℝ) ≤ 2 * Real.sqrt X := by
      have hs : Real.sqrt X ≤ 2 * (Q : ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hQfour])
      rw [div_le_iff₀ hQ0]
      calc
        (X : ℝ) = Real.sqrt X * Real.sqrt X := by rw [← pow_two, Real.sq_sqrt hX0.le]
        _ ≤ Real.sqrt X * (2 * Q) := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hratio : (q : ℝ) / B ^ 3 ≤ 8 * (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) := by
      calc
        (q : ℝ) / B ^ 3 = (q : ℝ) ^ 4 * ((X : ℝ) / Q) ^ 3 := by
          dsimp [B]; field_simp
        _ ≤ (q : ℝ) ^ 4 * (2 * Real.sqrt X) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hXdiv _) (by positivity)
        _ = _ := by
          rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hX0.le]
          norm_num
          ring
    apply Real.tsum_le_of_sum_le (fun n => by split_ifs <;> positivity)
    intro S
    rw [← sum_filter]
    let T := S.filter (fun n : ℤ => n < 0)
    let U := T.image (fun n : ℤ => (-n).toNat)
    have hnat : ∀ n ∈ T, ((-n).toNat : ℤ) = -n := fun n hn =>
      Int.toNat_of_nonneg (neg_nonneg.mpr ((mem_filter.mp hn).2).le)
    have hU : ∀ j ∈ U, 0 < j := by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
      have hn' := (mem_filter.mp hn).2
      omega
    have himage : (∑ n ∈ T, ‖fourierCoeff (arcSum X B q) n‖ ^ 2) =
        ∑ j ∈ U, ‖fourierCoeff (arcSum X B q) (-(j : ℤ))‖ ^ 2 := by
      rw [sum_image (fun a ha b hb he => by
        have h := congrArg (fun j : ℕ => (j : ℤ)) he
        rw [hnat a ha, hnat b hb] at h
        exact neg_injective h)]
      exact sum_congr rfl (fun n hn => by rw [hnat n hn, neg_neg])
    rw [himage]
    calc
      _ ≤ 4 * L ^ 2 * q / B ^ 3 := negative_arc_finite_sum hX0 hB0 hBhalf (by omega) hscale U hU
      _ = (4 * L ^ 2) * ((q : ℝ) / B ^ 3) := by ring
      _ ≤ (4 * L ^ 2) * (8 * (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hcsmall (show 0 ≤ (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) by positivity)]
  · have hq1 : q = 1 := by
      by_contra hne
      have h2 : 2 ≤ q := by omega
      have hx := Nat.le_sqrt'.mp (h2.trans hqX)
      omega
    subst q
    have hsmall : X ∈ Icc (1 : ℕ) 3 := mem_Icc.mpr ⟨hX, by omega⟩
    have hb : B = (X.sqrt : ℝ) / (X : ℝ) := by simp [B, Q]
    rw [hb]
    have hfirst : (∑' n : ℤ, if n < 0 then ‖fourierCoeff (arcSum X ((X.sqrt : ℝ) / X) 1) n‖ ^ 2 else 0) ≤ Csmall := by
      dsimp [Csmall]
      have hnonneg (Y : ℕ) (_ : Y ∈ Icc (1 : ℕ) 3) :
          0 ≤ ∑' n : ℤ, if n < 0 then ‖fourierCoeff (arcSum Y ((Y.sqrt : ℝ) / Y) 1) n‖ ^ 2 else 0 :=
        tsum_nonneg (fun n => by split_ifs <;> positivity)
      exact single_le_sum hnonneg hsmall
    have hpow : 1 ≤ (X : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    refine hfirst.trans ?_
    norm_num
    calc Csmall ≤ Csmall + 32 * L ^ 2 := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow



open LeanLab.ExceptionalSet (totient_lower_power)

set_option maxHeartbeats 1000000 in
/-- The exact negative-frequency input follows by summing the cut arc energies
with the model weights from Pintz and Althöfer page 8 display 4.14. -/
theorem offwindow_negative_model_energy (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (_hΘ2 : Θ < 3 / 4)
    (_hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (_hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if n < 0 then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨K, hK, hE⟩ := negative_arc_energy
  obtain ⟨C, hC, hφ⟩ := totient_lower_power (ε / 4) (by positivity)
  refine ⟨K * C ^ 4, by positivity, 1, fun X hX => ?_⟩
  let Q := Nat.sqrt X
  let S := Icc 1 Q
  let A := fun q : ℕ => arcSum X ((Q : ℝ) / (q * X)) q
  let w := fun q : ℕ => (ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2
  let E := fun q : ℕ => fun n : ℤ => if n < 0 then ‖fourierCoeff (A q) n‖ ^ 2 else 0
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hQX : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
  have hQX' : (Q : ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le_self X
  have hw0 (q : ℕ) : 0 ≤ w q := by dsimp [w]; positivity
  have hA (q : ℕ) : MemLp (A q) 2 haarAddCircle := by
    exact memLp_finsetSum (f := fun (a : ℕ) (z : AddCircle (1 : ℝ)) =>
       hArc X ((Q : ℝ) / (q * X)) (z - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) _
       (fun a _ => memLp_translate (memLp_hArc hX0 _) _)
  have hsum (q : ℕ) : Summable (E q) := by
    have hm := hA q
    have hs := (hasSum_sq_fourierCoeff (hm.toLp (A q))).summable
    rw [fourierCoeff_congr_ae (MemLp.coeFn_toLp hm)] at hs
    apply Summable.of_nonneg_of_le _ _ hs
    · intro n; dsimp [E]; split_ifs <;> positivity
    · intro n; dsimp [E]; split_ifs <;> first | exact le_rfl | positivity
  have hV (n : ℤ) : fourierCoeff (Vfun X Q Q) n = ∑ q ∈ S, (w q : ℂ) * fourierCoeff (A q) n := by
    let F := fun (q : ℕ) (z : AddCircle (1 : ℝ)) => (w q : ℂ) * A q z
    have he : Vfun X Q Q = ∑ q ∈ S, F q := by
      funext z
      simp only [Vfun, S, F, A, arcSum, Finset.sum_apply, Finset.mul_sum, w]
    rw [he, fourierCoeff.sum S F (fun q _ => ((hA q).const_mul (w q : ℂ)).integrable one_le_two), Finset.sum_apply]
    exact sum_congr rfl (fun q _ => fourierCoeff.const_mul _ _ _)
  have hcard : S.card = Q := by dsimp [S]; simp [Nat.card_Icc]
  have hp (n : ℤ) : (if n < 0 then ‖fourierCoeff (Vfun X Q Q) n‖ ^ 2 else 0) ≤
      (Q : ℝ) * ∑ q ∈ S, w q ^ 2 * E q n := by
    by_cases hn : n < 0
    · rw [ite_eq_left hn, hV]
      have hb := norm_sum_le S (fun q => (w q : ℂ) * fourierCoeff (A q) n)
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      have hc := sq_sum_le_card_mul_sum_sq (s := S) (f := fun q => ‖(w q : ℂ) * fourierCoeff (A q) n‖)
      simp only [hcard, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _), mul_pow] at hc
      simpa only [E, ite_eq_left hn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw0 _), mul_pow] using hc
    · simp [E, hn]
  have hs := (summable_sum (fun q (_ : q ∈ S) => (hsum q).mul_left (w q ^ 2))).mul_left (Q : ℝ)
  have hsL := Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hp hs
  have htail := hsL.tsum_le_tsum hp hs
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun q (_ : q ∈ S) => (hsum q).mul_left (w q ^ 2))] at htail
  simp_rw [tsum_mul_left] at htail
  have hpoint (q : ℕ) (hq : q ∈ S) : w q ^ 2 * (∑' n, E q n) ≤
      (K * C ^ 4) * ((X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ ε) := by
    obtain ⟨hq₁, hqQ⟩ := mem_Icc.mp hq
    have hqX : (q : ℝ) ≤ X := (by exact_mod_cast hqQ : (q : ℝ) ≤ (Q : ℝ)).trans hQX'
    have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hm : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := q)
      have h' : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by exact_mod_cast h
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) h' 2
    have hw : w q ≤ 1 / (q.totient : ℝ) ^ 2 := div_le_div_of_nonneg_right hm (by positivity)
    have hqφ : (q : ℝ) / q.totient ≤ C * (X : ℝ) ^ (ε / 4) := by
      have hh : (q : ℝ) / q.totient ≤ C * (q : ℝ) ^ (ε / 4) := by
        rw [div_le_iff₀ hφ0]
        simpa only [mul_assoc, mul_comm ((q : ℝ) ^ (ε / 4)) (q.totient : ℝ)] using hφ q hq₁
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqX (by positivity)) hC)
    calc
      _ ≤ w q ^ 2 * (K * (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hE X hX q hq₁ hqQ) (sq_nonneg _)
      _ ≤ ((1 : ℝ) / (q.totient : ℝ) ^ 2) ^ 2 * (K * (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw0 q) hw 2) (by positivity)
      _ = ((q : ℝ) / q.totient) ^ 4 * (K * (X : ℝ) ^ (3 / 2 : ℝ)) := by field_simp
      _ ≤ (C * (X : ℝ) ^ (ε / 4)) ^ 4 * (K * (X : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hqφ 4) (by positivity)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hX0.le]
        push_cast
        rw [show ε / 4 * 4 = ε by ring]
        ring
  let V := (K * C ^ 4) * ((X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ ε)
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  calc
    _ ≤ (Q : ℝ) * ∑ q ∈ S, w q ^ 2 * ∑' n, E q n := htail
    _ ≤ (Q : ℝ) * ∑ _ ∈ S, V := mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (by positivity)
    _ = (Q : ℝ) ^ 2 * V := by simp [hcard]; ring
    _ ≤ (X : ℝ) * V := mul_le_mul_of_nonneg_right hQX hV0
    _ = K * C ^ 4 * (X : ℝ) ^ (5 / 2 + ε) := by
      have he : (X : ℝ) * ((X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ ε) =
          (X : ℝ) ^ (5 / 2 + ε) := by
        rw [← Real.rpow_add hX0]
        calc
          _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (3 / 2 + ε) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ (1 + (3 / 2 + ε)) := (Real.rpow_add hX0 ..).symm
          _ = _ := by congr 1; ring
      dsimp [V]
      rw [mul_left_comm (X : ℝ) (K * C ^ 4), he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity)

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative.offwindow_negative_model_energy
#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative.negative_arc_energy
