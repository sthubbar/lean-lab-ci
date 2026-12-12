/-
P0069 page 43, display 5.2. This proves the lab bound for the top part of the
sharp cut. It uses the truncated Dirichlet integral, the integer square sum
and the arctangent kernel integral.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SieveConditionsC165
import LeanLab.PNTPort.Perron.Cutoff
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.BHP1997.Task792FarTop

open Classical Complex DecompC165b MeasureTheory
open intervalIntegral
open scoped BigOperators

/- The private cutoff and continuity proofs follow Fable1129M1CutSteps and
DQLeaf518Split. Their import chain timed out while building the lower certificate module. -/

private noncomputable def cutWeight (U N : ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ u in (0 : ℝ)..U, Real.sin (u * Real.log (N / (m : ℝ))) / u

private theorem exp_cuberoot_le_Y {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 8 ≤ x) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) hx
  have hL : 8 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 ≤ Real.log x := by linarith
  have ht0 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
  have ht3 : (Real.log x ^ (1 / 3 : ℝ)) ^ 3 = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  generalize Real.log x ^ (1 / 3 : ℝ) = s at ht0 ht3
  have hs2 : 2 ≤ s := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_nonneg ht0 ht0, mul_nonneg ht0 (mul_nonneg ht0 ht0)]
  have hs : s ≤ Real.log x * (11 / 20 + ε) := by
    nlinarith [mul_nonneg ht0 ht0, mul_nonneg ht0 (mul_nonneg ht0 ht0)]
  rw [Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr hs

/-- The sine integral in the variable of the truncated Dirichlet integral: `∫_0^U sin(ua) du/u = Si(aU)`. Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1. -/
private theorem sin_div_integral_eq {U a : ℝ} (hU : 0 ≤ U) :
    (∫ u in (0 : ℝ)..U, Real.sin (u * a) / u) = LeanLab.PNTPort.Perron.sineIntegral (a * U) := by
  have h1 : (∫ u in (0 : ℝ)..U, Real.sin (u * a) / u) =
      ∫ u in (0 : ℝ)..U, a * Real.sinc (a * u) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at hu
      rw [Set.uIoc_of_le hU] at hu; exact lt_irrefl _ hu.1
    rw [div_eq_iff hu0, LeanLab.PNTPort.Perron.mul_sinc_mul_mul, mul_comm]
  rw [h1, intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := U) Real.sinc a
  rw [smul_eq_mul] at h
  rw [h, LeanLab.PNTPort.Perron.sineIntegral, mul_zero]

/-- The sine integral is odd. -/
private theorem sineIntegral_neg (z : ℝ) : LeanLab.PNTPort.Perron.sineIntegral (-z) =
    -LeanLab.PNTPort.Perron.sineIntegral z := by
  unfold LeanLab.PNTPort.Perron.sineIntegral
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := z) Real.sinc
  simp only [Real.sinc_neg, neg_zero] at h
  rw [h]; exact intervalIntegral.integral_symm _ _

/-- The truncated Dirichlet discontinuous integral, Titchmarsh, The Theory of the Riemann Zeta
Function, Lemma 3.12, and Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1:
`(1/π) ∫_0^U sin(ua) du/u` is `1/2` for `a > 0` and `-1/2` for `a < 0` up to `1/(U |a|)`. -/
private theorem dirichlet_integral {U a : ℝ} (hU : 0 < U) (ha : a ≠ 0) :
    |(1 / Real.pi) * (∫ u in (0 : ℝ)..U, Real.sin (u * a) / u) -
      (if 0 < a then 1 / 2 else -(1 / 2))| ≤ 1 / (U * |a|) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  rw [sin_div_integral_eq hU.le]
  have key : ∀ z : ℝ, 0 < z →
      |1 / Real.pi * (LeanLab.PNTPort.Perron.sineIntegral z - Real.pi / 2)| ≤ 1 / z := by
    intro z hz
    have hb := LeanLab.PNTPort.Perron.abs_sineIntegral_sub_pi_div_two_le hz
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    calc 1 / Real.pi * |LeanLab.PNTPort.Perron.sineIntegral z - Real.pi / 2|
        ≤ 1 / Real.pi * (3 / z) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 3 / Real.pi * (1 / z) := by ring
      _ ≤ 1 * (1 / z) := mul_le_mul_of_nonneg_right
          (by rw [div_le_one hpi]; exact hpi3.le) (by positivity)
      _ = 1 / z := one_mul _
  rcases lt_or_gt_of_ne ha with h | h
  · rw [ite_eq_right (not_lt.mpr h.le), abs_of_neg h]
    have hz : 0 < -a * U := mul_pos (neg_pos.mpr h) hU
    have hk := key _ hz
    have e : 1 / Real.pi * LeanLab.PNTPort.Perron.sineIntegral (a * U) - -(1 / 2) =
        -(1 / Real.pi * (LeanLab.PNTPort.Perron.sineIntegral (-a * U) - Real.pi / 2)) := by
      rw [show -a * U = -(a * U) by ring, sineIntegral_neg]
      field_simp
      ring
    rw [e, abs_neg, show U * -a = -a * U by ring]
    exact hk
  · rw [ite_eq_left h, abs_of_pos h]
    have hz : 0 < a * U := mul_pos h hU
    have hk := key _ hz
    have e : 1 / Real.pi * LeanLab.PNTPort.Perron.sineIntegral (a * U) - 1 / 2 =
        1 / Real.pi * (LeanLab.PNTPort.Perron.sineIntegral (a * U) - Real.pi / 2) := by
      field_simp
    rw [e, show U * a = a * U by ring]
    exact hk

private theorem half_line_ne_zero (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- A Dirichlet polynomial is continuous on the line `Re s = 1/2`. -/
private theorem dirichlet_poly_continuous (J : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ m ∈ J, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  refine continuous_finsetSum _ fun m _ => ?_
  by_cases hm : (m : ℂ) = 0
  · have : (fun t : ℝ => c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = fun _ => 0 := by
      funext t; rw [hm, Complex.zero_cpow (half_line_ne_zero t)]; simp
    rw [this]; exact continuous_const
  · refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hm)) fun t => ?_
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (half_line_ne_zero t)).mpr hm

private theorem cutWeight_tail_le {Y N : ℝ} (hY : 2 ≤ Y) (hN : 0 < N) (hNY : N ≤ 3 * Y)
    {m : ℕ} (hm : 0 < m) (hmY : (m : ℝ) ≤ 3 * Y) (hne : N ≠ (m : ℝ)) :
    |cutWeight (Y ^ 3) N m - cutWeight (2 * Y) N m| ≤ 3 / |N - (m : ℝ)| := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hY0 : 0 < Y := by linarith
  let a := Real.log (N / (m : ℝ))
  have hlog : |N - (m : ℝ)| / (3 * Y) ≤ |a| := by
    rcases le_or_gt (m : ℝ) N with h | h
    · have h₀ := Real.one_sub_inv_le_log_of_pos (div_pos hN hm0)
      rw [inv_div, one_sub_div hN.ne'] at h₀
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hN hNY).trans (h₀.trans (le_abs_self _))
    · have h₀ := Real.one_sub_inv_le_log_of_pos (div_pos hm0 hN)
      rw [inv_div, one_sub_div hm0.ne'] at h₀
      have ha : Real.log ((m : ℝ) / N) = -a := by
        rw [← inv_div, Real.log_inv]
      rw [abs_of_neg (sub_neg.mpr h), neg_sub]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) hm0 hmY).trans
        ((h₀.trans_eq ha).trans (neg_le_abs _))
  have hd : 0 < |N - (m : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have ha : 0 < |a| := (div_pos hd (by positivity)).trans_le hlog
  let b : ℝ := if 0 < a then 1 / 2 else -(1 / 2)
  have h₂ : |cutWeight (Y ^ 3) N m - b| ≤ 1 / (Y ^ 3 * |a|) :=
    dirichlet_integral (by positivity) (abs_pos.mp ha)
  have h₁ : |cutWeight (2 * Y) N m - b| ≤ 1 / (2 * Y * |a|) :=
    dirichlet_integral (by positivity) (abs_pos.mp ha)
  have hU : 2 * Y ≤ Y ^ 3 := by nlinarith [mul_nonneg hY0.le (sub_nonneg.mpr hY)]
  calc
    _ ≤ |cutWeight (Y ^ 3) N m - b| + |b - cutWeight (2 * Y) N m| := abs_sub_le _ _ _
    _ ≤ 1 / (Y ^ 3 * |a|) + 1 / (2 * Y * |a|) := by
      rw [abs_sub_comm b]
      exact add_le_add h₂ h₁
    _ ≤ 1 / (2 * Y * |a|) + 1 / (2 * Y * |a|) := by
      exact add_le_add (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hU ha.le)) le_rfl
    _ = 1 / (Y * |a|) := by ring
    _ ≤ 3 / |N - (m : ℝ)| := by
      rw [div_le_div_iff₀ (by positivity) hd, one_mul]
      have h := (div_le_iff₀ (by positivity : 0 < 3 * Y)).mp hlog
      linarith only [h]

private theorem cutWeight_tail_square_sum (S : Finset ℕ) {Y : ℝ} (hY : 2 ≤ Y) (i : ℕ)
    (hi : (i : ℝ) + 1 / 2 ≤ 3 * Y) (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 3 * Y) :
    (∑ m ∈ S, |cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m -
        cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m| ^ 2) ≤
      36 * ∑' z : ℤ, 1 / (z : ℝ) ^ 2 := by
  let e : ℕ ↪ ℤ := ⟨fun m => 2 * (i : ℤ) + 1 - 2 * (m : ℤ), by
    intro m n h
    dsimp at h
    omega⟩
  let g : ℤ → ℝ := fun z => 1 / (z : ℝ) ^ 2
  have hg : Summable g := Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpoint (m : ℕ) (hm : m ∈ S) :
      |cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m - cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m| ^ 2 ≤
        36 * g (e m) := by
    have hein : e m ≠ 0 := by
      change 2 * (i : ℤ) + 1 - 2 * (m : ℤ) ≠ 0
      omega
    have heq : (e m : ℝ) = 2 * ((i : ℝ) + 1 / 2 - (m : ℝ)) := by
      change ((2 * (i : ℤ) + 1 - 2 * (m : ℤ) : ℤ) : ℝ) = 2 * ((i : ℝ) + 1 / 2 - (m : ℝ))
      push_cast
      ring
    have hne : (i : ℝ) + 1 / 2 ≠ m := by
      intro h
      have h' : (e m : ℝ) = 0 := by rw [heq, h, sub_self, mul_zero]
      exact hein (by exact_mod_cast h')
    have h := cutWeight_tail_le hY (by positivity : 0 < (i : ℝ) + 1 / 2) hi
      (hS m hm).1 (hS m hm).2 hne
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    have hd : |(e m : ℝ)| = 2 * |(i : ℝ) + 1 / 2 - (m : ℝ)| := by
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (3 / |(i : ℝ) + 1 / 2 - (m : ℝ)|) ^ 2 := hsq
      _ = 36 * g (e m) := by
        rw [show (3 : ℝ) / |(i : ℝ) + 1 / 2 - (m : ℝ)| = 6 / |(e m : ℝ)| by rw [hd]; ring,
          div_pow, sq_abs]
        norm_num [g, div_eq_mul_inv]
  calc
    _ ≤ ∑ m ∈ S, 36 * g (e m) := Finset.sum_le_sum hpoint
    _ = 36 * ∑ z ∈ S.map e, g z := by rw [Finset.mul_sum, Finset.sum_map]
    _ ≤ 36 * ∑' z : ℤ, g z := mul_le_mul_of_nonneg_left
      (hg.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num)

private theorem tailPolynomial_square_le {q : ℕ} (S : Finset ℕ) {Y : ℝ} (hY : 2 ≤ Y)
    (i : ℕ) (hi : (i : ℝ) + 1 / 2 ≤ 3 * Y)
    (hS : ∀ m ∈ S, Y ≤ (m : ℝ) ∧ (m : ℝ) ≤ 3 * Y)
    (hScard : (S.card : ℝ) ≤ 2 * Y) (c : ℕ → ℝ) (M : ℝ)
    (hc : ∀ m ∈ S, |c m| ≤ M) (t : ℝ) :
    ‖∑ m ∈ S,
        ((c m * (cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m -
          cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (72 * ∑' z : ℤ, 1 / (z : ℝ) ^ 2) * M ^ 2 := by
  let w (m : ℕ) := cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m -
    cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m
  let f (m : ℕ) := |w m|
  let g (m : ℕ) := |M| / Real.sqrt (m : ℝ)
  have hmpos (m : ℕ) (hm : m ∈ S) : 0 < m := by
    have h : (0 : ℝ) < (m : ℝ) := by linarith [(hS m hm).1]
    exact_mod_cast h
  have hf := cutWeight_tail_square_sum S hY i hi fun m hm => ⟨hmpos m hm, (hS m hm).2⟩
  have hpoint (m : ℕ) (hm : m ∈ S) :
      ‖((c m * w m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ f m * g m := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      Complex.norm_natCast_cpow_of_pos (hmpos m hm)]
    have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
    rw [hre, ← Real.sqrt_eq_rpow]
    have hχ := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) (m : ZMod q)
    have hmul := mul_le_mul_of_nonneg_right ((hc m hm).trans (le_abs_self M)) (abs_nonneg (w m))
    calc
      _ ≤ |M| * |w m| / Real.sqrt (m : ℝ) := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hχ (by positivity)).trans (by simpa using hmul)) (Real.sqrt_nonneg _)
      _ = f m * g m := by simp only [f, g]; ring
  have hg : ∑ m ∈ S, g m ^ 2 ≤ 2 * M ^ 2 := by
    calc
      _ ≤ ∑ _m ∈ S, M ^ 2 / Y := by
        apply Finset.sum_le_sum
        intro m hm
        rw [show g m ^ 2 = M ^ 2 / (m : ℝ) by
          simp [g, div_pow, sq_abs, Real.sq_sqrt]]
        exact div_le_div_of_nonneg_left (sq_nonneg M) (by linarith) (hS m hm).1
      _ = (S.card : ℝ) * (M ^ 2 / Y) := by simp [nsmul_eq_mul]
      _ ≤ 2 * Y * (M ^ 2 / Y) := mul_le_mul_of_nonneg_right hScard (by positivity)
      _ = 2 * M ^ 2 := by field_simp
  have hn := (norm_sum_le S _).trans (Finset.sum_le_sum hpoint)
  calc
    _ ≤ (∑ m ∈ S, f m * g m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (∑ m ∈ S, f m ^ 2) * ∑ m ∈ S, g m ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S f g
    _ ≤ (36 * ∑' z : ℤ, 1 / (z : ℝ) ^ 2) * (2 * M ^ 2) :=
      mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem integral_le_of_sq_bound (S : Finset ℕ) (d : ℕ → ℂ) {B T u v : ℝ}
    (hT : 0 < T) (huv : u ≤ v) (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ B) :
    (∫ t in u..v, ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) ≤ 4 * B / T := by
  have hC : ∀ t : ℝ, 0 < T ^ 2 + t ^ 2 := fun t => by positivity
  have hi : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
      volume u v :=
    (Continuous.div ((dirichlet_poly_continuous S d).norm.pow 2) (by fun_prop)
      fun t => (hC t).ne').intervalIntegrable u v
  have hj : IntervalIntegrable (fun t : ℝ => B * (T ^ 2 + t ^ 2)⁻¹) volume u v := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((by fun_prop : Continuous (fun t : ℝ => T ^ 2 + t ^ 2)).inv₀
      fun t => (hC t).ne')
  have hm := intervalIntegral.integral_mono_on huv hi hj fun t _ => by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB t) (inv_nonneg.mpr (hC t).le)
  refine hm.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hT.ne']
  have hsmall : Real.arctan (v / T) - Real.arctan (u / T) ≤ 4 := by
    linarith [Real.arctan_lt_pi_div_two (v / T), Real.neg_pi_div_two_lt_arctan (u / T), Real.pi_lt_four]
  calc B * (T⁻¹ * (Real.arctan (v / T) - Real.arctan (u / T)))
      ≤ B * (T⁻¹ * 4) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hT.le)) hB0
    _ = 4 * B / T := by ring

private theorem sieveQ_large_for_tail {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 128 ≤ x) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4) ≤ (sieveQ ε x : ℝ) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hL : 128 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hL0 : 0 < Real.log x := by linarith
  let s := Real.log x ^ (1 / 3 : ℝ)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0.le _
  have hs3 : s ^ 3 = Real.log x := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hs4 : 4 ≤ s := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h hs0 (by decide : 3 ≠ 0)
    rw [hs3] at hpow
    norm_num at hpow
    linarith
  have hs16 : 16 * s ≤ Real.log x := by
    rw [← hs3]
    nlinarith [mul_nonneg hs0 (show 0 ≤ s ^ 2 - 16 by nlinarith)]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have h4E : 4 * Real.exp (s / 4) ≤ x ^ (1 / 32 : ℝ) := by
    calc (4 : ℝ) * Real.exp (s / 4) = Real.exp (Real.log 4 + s / 4) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      _ ≤ Real.exp (Real.log x * (1 / 32 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = x ^ (1 / 32 : ℝ) := (Real.rpow_def_of_pos hx0 _).symm
  let γ := (11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5)
  have hγ : (1 / 32 : ℝ) ≤ γ := by dsimp [γ]; linarith
  have hx1 : 1 ≤ x := by
    have := Real.exp_monotone (by norm_num : (0 : ℝ) ≤ 128)
    rw [Real.exp_zero] at this
    exact this.trans hx
  have hpow := h4E.trans (Real.rpow_le_rpow_of_exponent_le hx1 hγ)
  have hQ : sieveQ ε x = ⌊x ^ γ / 2⌋₊ := by
    unfold sieveQ
    rw [← Real.rpow_mul (Real.rpow_nonneg hx0.le _), show
      (2 : ℝ) * (1 / 16 - 1 / 10 ^ 5) * (1 / 2 : ℝ) = 1 / 16 - 1 / 10 ^ 5 by ring,
      ← Real.rpow_mul hx0.le]
  rw [hQ]
  have hfloor := Nat.lt_floor_add_one (x ^ γ / 2)
  have hge : 1 ≤ Real.exp (s / 4) := Real.one_le_exp (by positivity)
  change Real.exp (s / 4) ≤ (⌊x ^ γ / 2⌋₊ : ℝ)
  linarith

private noncomputable abbrev i52 (S : Finset ℕ) (c : ℕ → ℂ) (T a Y : ℝ) : ℝ :=
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

/-- P0069 page 43 display 5.2 and the lab sharp cut. The top shift interval has
an exact finite bound from the truncated Dirichlet integral and a square sum. -/
theorem far_top {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      i52 (rightInterval ε x)
        (fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
              cutWeight (2 * x ^ (11 / 20 + ε)) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q))
        (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) ≤
        K * Real.log x ^ k *
          (i52 (rightInterval ε x)
            (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
            (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) +
           Real.sqrt (i52 (rightInterval ε x)
             (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
             (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  let C : ℝ := ∑' z : ℤ, 1 / (z : ℝ) ^ 2
  let K := max (Real.exp 128) (576 * C)
  have hC : 0 ≤ C := tsum_nonneg fun _ => by positivity
  have hK : 0 ≤ K := (Real.exp_pos _).le.trans (le_max_left _ _)
  refine ⟨K, 0, hK, le_rfl, fun x hx q hq hqQ c M hc i hi => ?_⟩
  have hx128 : Real.exp 128 ≤ x := (le_max_left _ _).trans hx
  have hx8 : Real.exp 8 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx128
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx128
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set T : ℝ := Y / ((q : ℝ) * sieveQ ε x) with hTdef
  set U : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hUdef
  set V : ℝ := Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) with hVdef
  set E : ℝ := Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) with hEdef
  let S := rightInterval ε x
  let d (m : ℕ) := ((c m * (cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m -
    cutWeight (2 * Y) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
    (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let d0 (m : ℕ) := (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)
  change i52 S d T U Y ≤ K * Real.log x ^ (0 : ℝ) *
    (i52 S d0 T V Y + Real.sqrt (i52 S d0 T V Y * (M ^ 2 * (Y / T ^ 2)))) +
      K * (M ^ 2 * (Y / T ^ 2)) * E
  have hL : 128 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx128
  have hY : 2 ≤ Y := by
    rw [hYdef, Real.rpow_def_of_pos hx0]
    have hExp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact hExp.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log x) hε.le]))
  have hT : 0 < T := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hQ' : (0 : ℝ) < sieveQ ε x := by exact_mod_cast (show 0 < sieveQ ε x by omega)
    rw [hTdef]
    exact div_pos (by linarith) (mul_pos hq' hQ')
  have hU : U ≤ Y := exp_cuberoot_le_Y hε hx8
  have hV : V ≤ Y := (Real.exp_le_exp.mpr (by
    have hh : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith)).trans hU
  have hS (m : ℕ) (hm : m ∈ S) : Y ≤ (m : ℝ) ∧ (m : ℝ) ≤ 3 * Y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    change ⌊Y⌋₊ < m at hlo
    change m ≤ ⌊2 * Y⌋₊ at hhi
    have hmhi := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (show 0 ≤ 2 * Y by linarith))
    exact ⟨(Nat.lt_of_floor_lt hlo).le, hmhi.trans (by linarith)⟩
  have hScard : (S.card : ℝ) ≤ 2 * Y := by
    unfold S rightInterval
    rw [← hYdef, Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by linarith))
  have hiY : (i : ℝ) + 1 / 2 ≤ 3 * Y := by
    have hiR := (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2).trans
      (Nat.floor_le (show 0 ≤ 2 * Y by linarith))
    linarith
  have hB : ∀ t : ℝ, ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (72 * C) * M ^ 2 := tailPolynomial_square_le S hY i hiY hS hScard c M hc
  have hB0 : 0 ≤ (72 * C) * M ^ 2 := by positivity
  have hminus := integral_le_of_sq_bound S d hT (neg_le_neg hU) hB0 hB
  have hplus := integral_le_of_sq_bound S d hT hU hB0 hB
  have hsum : i52 S d T U Y ≤ 576 * C * M ^ 2 / T := by
    calc
      _ ≤ 4 * (72 * C * M ^ 2) / T + 4 * (72 * C * M ^ 2) / T := add_le_add hminus hplus
      _ = _ := by ring
  have hsize : T ≤ Y * E := by
    have hlarge := sieveQ_large_for_tail hε hx128
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hm := mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (sieveQ ε x) : (0 : ℝ) ≤ _)
    rw [one_mul] at hm
    calc T ≤ Y / Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4) :=
          div_le_div_of_nonneg_left (by linarith) (Real.exp_pos _) (hlarge.trans hm)
      _ = Y * E := by
        rw [hEdef, show -(1 / 4 : ℝ) * Real.log x ^ (1 / 3 : ℝ) =
          -(Real.log x ^ (1 / 3 : ℝ) / 4) by ring, Real.exp_neg, div_eq_mul_inv]
  have htail : i52 S d T U Y ≤ K * (M ^ 2 * (Y / T ^ 2)) * E := by
    calc
      _ ≤ 576 * C * M ^ 2 / T := hsum
      _ = (576 * C) * (M ^ 2 / T ^ 2) * T := by field_simp
      _ ≤ K * (M ^ 2 / T ^ 2) * (Y * E) := mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hsize hT.le (by positivity)
      _ = K * (M ^ 2 * (Y / T ^ 2)) * E := by ring
  have hF : 0 ≤ i52 S d0 T V Y := add_nonneg
    (intervalIntegral.integral_nonneg (neg_le_neg hV) fun t _ => by positivity)
    (intervalIntegral.integral_nonneg hV fun t _ => by positivity)
  exact htail.trans (le_add_of_nonneg_left (by positivity))

example (R : ℝ) : ∃ x : ℝ, R ≤ x ∧ 1 ≤ sieveQ (1 / 10 ^ 9) x ∧
    (rightInterval (1 / 10 ^ 9) x).Nonempty := by
  let x := max R (Real.exp 128)
  let Y := x ^ (11 / 20 + 1 / 10 ^ 9 : ℝ)
  have hx : Real.exp 128 ≤ x := le_max_right _ _
  have hx0 := (Real.exp_pos _).trans_le hx
  have hL : 128 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hY : 1 ≤ Y := by
    have hx1 : 1 ≤ x := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp 128 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ x := hx
    exact Real.one_le_rpow hx1 (by norm_num)
  have hQ : 1 ≤ sieveQ (1 / 10 ^ 9) x := by
    have hLarge := sieveQ_large_for_tail (by norm_num : 0 < (1 / 10 ^ 9 : ℝ)) hx
    have hExp : 1 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4) := by
      apply Real.one_le_exp
      exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
    exact_mod_cast hExp.trans hLarge
  refine ⟨x, le_max_left _ _, hQ, ⌊Y⌋₊ + 1, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · change ⌊Y⌋₊ < ⌊Y⌋₊ + 1
    omega
  · change ⌊Y⌋₊ + 1 ≤ ⌊2 * Y⌋₊
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (show 0 ≤ Y by linarith)]

set_option pp.fullNames true in
#print axioms cutWeight_tail_le
set_option pp.fullNames true in
#print axioms cutWeight_tail_square_sum
set_option pp.fullNames true in
#print axioms tailPolynomial_square_le
set_option pp.fullNames true in
#print axioms integral_le_of_sq_bound
set_option pp.fullNames true in
#print axioms sieveQ_large_for_tail

end LeanLab.BHP1997.Task792FarTop

#print axioms LeanLab.BHP1997.Task792FarTop.far_top
