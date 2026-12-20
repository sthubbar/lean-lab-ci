/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2. CLOUD S5, burst fable-20261129, step
m1-cutsplit, stacked on Fable1129M1Cut.lean.

The next layer under the LEAF `Fable1129M1Cut.leaf_cut_inequality`. The sharp cut
`1[m ≤ i]` is replaced by the truncated Dirichlet integral. Because the multiplier
`cutWeight U N m = (1/π) ∫_0^U sin(u log(N/m)) du/u` does not depend on the height t, the
prefix polynomial is, at EVERY height,

  P(t) = G(t)/2 + Hnear(t) + Hfar(t) + E(t),

four Dirichlet polynomials over J: G the full one, Hnear with coefficients
`c(m) cutWeight (T0/2) N m`, Hfar with `c(m) (cutWeight (Y^3) N m - cutWeight (T0/2) N m)`,
E with `c(m) (1[m ≤ i] - 1/2 - cutWeight (Y^3) N m)`, `N = i + 1/2`. No principal value
integral and no measurability question is left in the assembly.

* LEAF `leaf_cut_main_near`: display 5.2 for Hnear, shifts of the height up to `T0/2`.
* LEAF `leaf_cut_main_far`: display 5.2 for Hfar, shifts from `T0/2` to `Y^3`.
* PROVED `dirichlet_integral`, the truncated Dirichlet discontinuous integral with error
  `1/(U |a|)`, from the lab port `PNTPort.Perron.abs_sineIntegral_sub_pi_div_two_le`.
* PROVED `cut_error`: display 5.2 for E, at most `(288 + e^8) M^2 D exp(-L^(1/3)/4)`.
* PROVED from the two LEAFs: `cut_main`, and `leaf_cut_inequality_of_steps`, the exact type
  of the parent.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Cut
import LeanLab.BHP1997.Fable1129M1CutNearProof
import LeanLab.PNTPort.Perron.Cutoff

namespace LeanLab.BHP1997.Fable1129M1CutSteps
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open Fable1129M1Cut
open scoped BigOperators
open MeasureTheory

/-- The truncated Dirichlet discontinuous integral, Titchmarsh, The Theory of the Riemann
Zeta Function, Lemma 3.12, and Montgomery Vaughan, Multiplicative Number Theory I, Section
5.1: `(1/π) ∫_0^U sin(u log(N/m)) du/u`, which is `1/2` for `m < N` and `-1/2` for `m > N`
up to an error `2/(π U |log(N/m)|)`. It is the smooth stand in for the cut `1[m ≤ i] - 1/2`
of the lab prefix under P0069 page 43 display 5.2, with `N = i + 1/2`. -/
noncomputable def cutWeight (U N : ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ u in (0 : ℝ)..U, Real.sin (u * Real.log (N / (m : ℝ))) / u

/-- The two ranges `a ≤ |t| ≤ Y` of display 5.2 of P0069 page 43 for the Dirichlet polynomial
with coefficients `c` over `S` on the line 1/2 and the weight `1/(T^2 + t^2)`. -/
local notation "I52[" S ", " c ", " T ", " a ", " Y "]" =>
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

/-- The size relation `T0 = exp(L^(1/3)) ≤ Y = x^(11/20 + ε)` of P0069 page 43 for
`x ≥ exp 8`. -/
theorem exp_cuberoot_le_Y {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 8 ≤ x) :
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
    push_neg at hlt
    nlinarith [mul_nonneg ht0 ht0, mul_nonneg ht0 (mul_nonneg ht0 ht0)]
  have hs : s ≤ Real.log x * (11 / 20 + ε) := by
    nlinarith [mul_nonneg ht0 ht0, mul_nonneg ht0 (mul_nonneg ht0 ht0)]
  rw [Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr hs

/-- The sine integral in the variable of the truncated Dirichlet integral: `∫_0^U sin(ua) du/u = Si(aU)`. Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1. -/
theorem sin_div_integral_eq {U a : ℝ} (hU : 0 ≤ U) :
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
theorem sineIntegral_neg (z : ℝ) : LeanLab.PNTPort.Perron.sineIntegral (-z) =
    -LeanLab.PNTPort.Perron.sineIntegral z := by
  unfold LeanLab.PNTPort.Perron.sineIntegral
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := z) Real.sinc
  simp only [Real.sinc_neg, neg_zero] at h
  rw [h]; exact intervalIntegral.integral_symm _ _

/-- The truncated Dirichlet discontinuous integral, Titchmarsh, The Theory of the Riemann Zeta
Function, Lemma 3.12, and Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1:
`(1/π) ∫_0^U sin(ua) du/u` is `1/2` for `a > 0` and `-1/2` for `a < 0` up to `1/(U |a|)`. -/
theorem dirichlet_integral {U a : ℝ} (hU : 0 < U) (ha : a ≠ 0) :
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
  · rw [if_neg (not_lt.mpr h.le), abs_of_neg h]
    have hz : 0 < -a * U := mul_pos (neg_pos.mpr h) hU
    have hk := key _ hz
    have e : 1 / Real.pi * LeanLab.PNTPort.Perron.sineIntegral (a * U) - -(1 / 2) =
        -(1 / Real.pi * (LeanLab.PNTPort.Perron.sineIntegral (-a * U) - Real.pi / 2)) := by
      rw [show -a * U = -(a * U) by ring, sineIntegral_neg]
      field_simp
      ring
    rw [e, abs_neg, show U * -a = -a * U by ring]
    exact hk
  · rw [if_pos h, abs_of_pos h]
    have hz : 0 < a * U := mul_pos h hU
    have hk := key _ hz
    have e : 1 / Real.pi * LeanLab.PNTPort.Perron.sineIntegral (a * U) - 1 / 2 =
        1 / Real.pi * (LeanLab.PNTPort.Perron.sineIntegral (a * U) - Real.pi / 2) := by
      field_simp
    rw [e, show U * a = a * U by ring]
    exact hk

/-- For the cut at `N = i + 1/2` of P0069 page 43 display 5.2 and integers `m, i ≤ 2Y`:
`|log(N/m)| ≥ 1/(6Y)`, positive exactly when `m ≤ i`. -/
theorem cut_log_bound {Y : ℝ} (hY : 1 ≤ Y) {i m : ℕ} (hi : i ≤ ⌊2 * Y⌋₊) (hm1 : 1 ≤ m)
    (hm : m ≤ ⌊2 * Y⌋₊) :
    (m ≤ i → 1 / (6 * Y) ≤ Real.log (((i : ℝ) + 1 / 2) / (m : ℝ))) ∧
    (¬ m ≤ i → Real.log (((i : ℝ) + 1 / 2) / (m : ℝ)) ≤ -(1 / (6 * Y))) := by
  have hi' : (i : ℝ) ≤ 2 * Y := le_trans (Nat.cast_le.mpr hi) (Nat.floor_le (by linarith))
  have hm' : (m : ℝ) ≤ 2 * Y := le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by linarith))
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hN : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
  constructor
  · intro h
    have hmi : (m : ℝ) ≤ i := by exact_mod_cast h
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hN (by linarith : (0 : ℝ) < m))
    rw [inv_div] at h1
    refine le_trans ?_ h1
    rw [one_sub_div hN.ne', div_le_div_iff₀ (by positivity) hN]
    nlinarith
  · intro h
    have hmi : (i : ℝ) + 1 ≤ m := by push_neg at h; exact_mod_cast h
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : (0 : ℝ) < m) hN)
    rw [inv_div] at h1
    have h2 : Real.log (((i : ℝ) + 1 / 2) / (m : ℝ)) = -Real.log ((m : ℝ) / ((i : ℝ) + 1 / 2)) := by
      rw [← Real.log_inv, inv_div]
    rw [h2, neg_le_neg_iff]
    refine le_trans ?_ h1
    rw [one_sub_div (by linarith : (m : ℝ) ≠ 0), div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

/-- The truncated Dirichlet integral with `U = Y^3` reproduces the cut `1[m ≤ i] - 1/2` on J up
to `6/Y^2`. Titchmarsh Lemma 3.12 in the lab form for the prefix of display 5.2, page 43. -/
theorem cut_weight_error {Y : ℝ} (hY : 1 ≤ Y) {i m : ℕ} (hi : i ≤ ⌊2 * Y⌋₊) (hm1 : 1 ≤ m)
    (hm : m ≤ ⌊2 * Y⌋₊) :
    |(if m ≤ i then (1 : ℝ) else 0) - 1 / 2 - cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m| ≤
      6 / Y ^ 2 := by
  obtain ⟨h1, h2⟩ := cut_log_bound hY hi hm1 hm
  have hY0 : 0 < Y := by linarith
  have h6 : 0 < 1 / (6 * Y) := by positivity
  have hU : 0 < Y ^ 3 := by positivity
  have key : ∀ a : ℝ, a ≠ 0 → 1 / (6 * Y) ≤ |a| → 1 / (Y ^ 3 * |a|) ≤ 6 / Y ^ 2 := by
    intro a _ hab
    have ha0 : 0 < |a| := lt_of_lt_of_le h6 hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 ≤ 6 * Y * |a| := by
      have := mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℝ) ≤ 6 * Y)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith [mul_nonneg (sq_nonneg Y) (sub_nonneg.mpr this)]
  unfold cutWeight
  by_cases h : m ≤ i
  · have ha := h1 h
    have ha0 : 0 < Real.log (((i : ℝ) + 1 / 2) / (m : ℝ)) := lt_of_lt_of_le h6 ha
    have hd := dirichlet_integral hU ha0.ne'
    rw [if_pos ha0] at hd
    rw [if_pos h]
    have := key _ ha0.ne' (le_trans ha (le_abs_self _))
    rw [show ∀ w : ℝ, (1 : ℝ) - 1 / 2 - w = -(w - 1 / 2) from fun w => by ring, abs_neg]
    exact hd.trans this
  · have ha := h2 h
    have ha0 : Real.log (((i : ℝ) + 1 / 2) / (m : ℝ)) < 0 := by linarith
    have hd := dirichlet_integral hU ha0.ne
    rw [if_neg (not_lt.mpr ha0.le)] at hd
    rw [if_neg h]
    have := key _ ha0.ne (by rw [abs_of_neg ha0]; linarith)
    rw [show ∀ w : ℝ, (0 : ℝ) - 1 / 2 - w = -(w - -(1 / 2)) from fun w => by ring, abs_neg]
    exact hd.trans this

/-- Trivial bound for a Dirichlet polynomial on the line 1/2: at most the number of terms
times the largest coefficient. -/
theorem poly_trivial_bound (S : Finset ℕ) (d : ℕ → ℂ) {η : ℝ}
    (hd : ∀ m ∈ S, 1 ≤ m ∧ ‖d m‖ ≤ η) (t : ℝ) :
    ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ S.card * η := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
  obtain ⟨hm1, hdm⟩ := hd m hm
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
  rw [hre]
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hm1) (by norm_num)
  exact (div_le_self (norm_nonneg _) h1).trans hdm

/-- One range of display 5.2 of P0069 page 43 under a uniform bound B for the polynomial:
at most the length times `B^2/T^2`. -/
theorem range52_trivial (S : Finset ℕ) (d : ℕ → ℂ) {B T u v : ℝ} (hT : 0 < T) (huv : u ≤ v)
    (hB : ∀ t : ℝ, ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ B) :
    (∫ t in u..v, ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) ≤ (v - u) * (B ^ 2 / T ^ 2) := by
  have hi : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
      volume u v :=
    (Continuous.div ((dirichlet_poly_continuous S d).norm.pow 2) (by fun_prop)
      fun t => by positivity).intervalIntegrable u v
  have hm := intervalIntegral.integral_mono_on huv hi
    (intervalIntegrable_const (c := B ^ 2 / T ^ 2)) fun t _ => by
      have h1 : ‖∑ m ∈ S, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hB t) 2
      exact div_le_div₀ (sq_nonneg B) h1 (by positivity) (by nlinarith [sq_nonneg t])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hm

/-- Real arithmetic of the error piece. -/
theorem err_arith {I Y T B M E e8 : ℝ} (hY : 1 ≤ Y) (hT : 0 < T) (hI : I ≤ 2 * Y * (B ^ 2 / T ^ 2))
    (hB0 : 0 ≤ B) (hB : B ≤ 12 * |M| / Y) (hE : 1 / Y ≤ E) (he8 : 0 ≤ e8) :
    I ≤ (288 + e8) * (M ^ 2 * (Y / T ^ 2)) * E := by
  have hY0 : 0 < Y := by linarith
  have hB2 : B ^ 2 ≤ 144 * M ^ 2 / Y ^ 2 := by
    have := pow_le_pow_left₀ hB0 hB 2
    rw [div_pow, mul_pow, sq_abs] at this
    linarith
  have h1 : 2 * Y * (B ^ 2 / T ^ 2) ≤ 2 * Y * (144 * M ^ 2 / Y ^ 2 / T ^ 2) := by gcongr
  have h2 : 2 * Y * (144 * M ^ 2 / Y ^ 2 / T ^ 2) = 288 * (M ^ 2 * (Y / T ^ 2)) * (1 / Y ^ 2) := by
    field_simp
    ring
  have h3 : 1 / Y ^ 2 ≤ 1 / Y := by
    rw [div_le_div_iff₀ (by positivity) hY0]
    nlinarith
  have hD : 0 ≤ M ^ 2 * (Y / T ^ 2) := by positivity
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have h4 : 288 * (M ^ 2 * (Y / T ^ 2)) * (1 / Y ^ 2) ≤ 288 * (M ^ 2 * (Y / T ^ 2)) * E :=
    mul_le_mul_of_nonneg_left (h3.trans hE) (by positivity)
  have h5 : 0 ≤ e8 * (M ^ 2 * (Y / T ^ 2)) * E := by positivity
  nlinarith

/-- The error piece of the truncation under display 5.2 of P0069 page 43: the polynomial with
coefficients `c(m) (1[m ≤ i] - 1/2 - cutWeight (Y^3) (i + 1/2) m)` has 5.2 integral at most
`(288 + e^8) M^2 D exp(-L^(1/3)/4)`, by `cut_weight_error`, the trivial bound and `Y ≥ T0`. -/
theorem cut_error {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * ((if m ≤ i then 1 else 0) - 1 / 2 -
              cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  refine ⟨288 + Real.exp 8, by positivity, fun x hx q hq hqs c M hc i hi => ?_⟩
  have he8 : Real.exp 8 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) he8
  have hl1 : 0 ≤ Real.log x := by
    apply Real.log_nonneg
    exact le_trans (Real.one_le_exp (by norm_num)) he8
  have hlp : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hl1 _
  have hT0Y := exp_cuberoot_le_Y hε he8
  have hT01 : 1 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.one_le_exp hlp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  generalize hYdef : x ^ (11 / 20 + ε) = Y at *
  have hY1 : 1 ≤ Y := hT01.trans hT0Y
  have hY0 : 0 < Y := by linarith
  have hT : 0 < Y / (q * sieveQ ε x) := div_pos hY0 (by positivity)
  have hi2 : i ≤ ⌊2 * Y⌋₊ := (Finset.mem_Icc.mp hi).2
  have hd : ∀ m ∈ rightInterval ε x, 1 ≤ m ∧
      ‖((c m * ((if m ≤ i then 1 else 0) - 1 / 2 -
              cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤ |M| * (6 / Y ^ 2) := by
    intro m hm
    have hcm := hc m hm
    unfold rightInterval at hm
    rw [hYdef] at hm
    obtain ⟨hma, hmb⟩ := Finset.mem_Ioc.mp hm
    have hm1 : 1 ≤ m := by omega
    refine ⟨hm1, ?_⟩
    have hw := cut_weight_error hY1 hi2 hm1 hmb
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hχ := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) (m : ZMod q)
    have hcM : |c m| ≤ |M| := hcm.trans (le_abs_self _)
    calc |c m| * |(if m ≤ i then (1 : ℝ) else 0) - 1 / 2 -
              cutWeight (Y ^ 3) ((i : ℝ) + 1 / 2) m| *
            ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖
        ≤ |M| * (6 / Y ^ 2) * 1 :=
          mul_le_mul (mul_le_mul hcM hw (abs_nonneg _) (abs_nonneg _)) hχ (norm_nonneg _)
            (by positivity)
      _ = |M| * (6 / Y ^ 2) := mul_one _
  have hcard : ((rightInterval ε x).card : ℝ) ≤ 2 * Y := by
    unfold rightInterval
    rw [hYdef, Nat.card_Ioc]
    exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.floor_le (by linarith))
  have hB := poly_trivial_bound (rightInterval ε x) _ hd
  have r1 := range52_trivial (rightInterval ε x) _ hT (neg_le_neg hT0Y) hB
  have r2 := range52_trivial (rightInterval ε x) _ hT hT0Y hB
  have hBn : 0 ≤ ((rightInterval ε x).card : ℝ) * (|M| * (6 / Y ^ 2)) := by positivity
  have hBle : ((rightInterval ε x).card : ℝ) * (|M| * (6 / Y ^ 2)) ≤ 12 * |M| / Y := by
    calc ((rightInterval ε x).card : ℝ) * (|M| * (6 / Y ^ 2)) ≤ 2 * Y * (|M| * (6 / Y ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 12 * |M| / Y := by field_simp; ring
  have hE : 1 / Y ≤ Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
    have h1 : 1 / Y ≤ 1 / Real.exp (Real.log x ^ (1 / 3 : ℝ)) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hT0Y
    rw [one_div (Real.exp _), ← Real.exp_neg] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  refine err_arith hY1 hT ?_ hBn hBle hE (Real.exp_pos 8).le
  have hnn : 0 ≤ (((rightInterval ε x).card : ℝ) * (|M| * (6 / Y ^ 2))) ^ 2 /
      (Y / (q * sieveQ ε x)) ^ 2 := by positivity
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ))) hnn]


/-! ### The two LEAFs

`cutWeight V N m` is the multiplier of the operator
`G ↦ (1/(2πi)) ∫_0^V (N^(iu) G(t + u) - N^(-iu) G(t - u)) du/u`, a PROPER integral because the
bracket vanishes at `u = 0`. So Hnear moves the height by at most `T0/2` and Hfar by between
`T0/2` and `Y^3`. Both bounds have the shape of the parent,
`K L^k (F + sqrt(F M^2 D)) + K M^2 D exp(-L^(1/3)/4)`. Powers of L are free, so a dyadic
decomposition in u with Cauchy's inequality on each block replaces the L^2 theory of the
Hilbert transform. Hand check in notes/fable-20261129/BHP1997-m1-cutsplit.md. -/

/-- LEAF: the near piece of the truncation under display 5.2 of P0069 page 43. Class MEDIUM.
Shifts `u ≤ T0/2` of the height: for `T0 ≤ |t| ≤ Y` the shifted height v has
`|t|/2 ≤ |v| ≤ 3|t|/2`, the weights at t and v agree within the factor 9/4, v stays in the
range of F except for `Y < |v| ≤ Y + T0/2`, which the mean value theorem of Montgomery
Vaughan, Multiplicative Number Theory I, Section 7.1 Corollary 3 bounds by `M^2 D (T2/Y)^2`.
Dyadic blocks in u and Cauchy's inequality give `C L^2 (F + M^2 D Y^(-1/10))`. -/
theorem leaf_cut_main_near {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  exact Fable1129M1CutNearProof.leaf_cut_main_near_closed hε hε8

/-- LEAF: the far piece of the truncation under display 5.2 of P0069 page 43. Class MEDIUM,
the larger of the two. Shifts `T0/2 ≤ u ≤ Y^3` of the height. Heights `|v| < T0^(1/2)` are at
distance at least `|t|/2` and cost `M^2 D T0^(-1/2)` by Cauchy's inequality and the mean
value theorem of Montgomery Vaughan Section 7.1 Corollary 3; heights in the range of F cost
`L^2 (F + sqrt(F M^2 D))`; heights above Y cost `M^2 D L^2 T2/Y`. -/
theorem leaf_cut_main_far {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
              cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  sorry

/-- The prefix polynomial is half the full one plus the main piece plus the error piece, at
every height. The lab's form of the truncated Perron step of P0069 page 22 for the prefix of
display 5.2 on page 43; pure algebra, because `cutWeight` does not depend on the height. -/
theorem prefix_three_pieces (J : Finset ℕ) (c W : ℕ → ℝ) (χ : ℕ → ℂ) (i : ℕ) (t : ℝ) :
    ∑ m ∈ J.filter (fun m => m ≤ i), (c m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      1 / 2 * (∑ m ∈ J, (c m : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ J, ((c m * W m : ℝ) : ℂ) * χ m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ J, ((c m * ((if m ≤ i then 1 else 0) - 1 / 2 - W m) : ℝ) : ℂ) * χ m /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> push_cast <;> ring

/-- One range of display 5.2 of P0069 page 43 for a polynomial that is `G/2 + H + E`:
at most three times the sum of the three integrals, by `|a/2 + b + c|^2 ≤ 3(a^2 + b^2 + c^2)`. -/
theorem range52_three (S' S : Finset ℕ) (p g h e : ℕ → ℂ) {T u v : ℝ} (hT : 0 < T) (huv : u ≤ v)
    (hsum : ∀ t : ℝ, ∑ m ∈ S', p m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      1 / 2 * (∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) :
    (∫ t in u..v, ‖∑ m ∈ S', p m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) ≤
      3 * ((∫ t in u..v, ‖∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      (∫ t in u..v, ‖∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      (∫ t in u..v, ‖∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2))) := by
  have hi : ∀ (S : Finset ℕ) (c : ℕ → ℂ), IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
      volume u v := fun S c =>
    (Continuous.div ((dirichlet_poly_continuous S c).norm.pow 2) (by fun_prop)
      fun t => by positivity).intervalIntegrable u v
  have key : ∀ t : ℝ, ‖∑ m ∈ S', p m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2) ≤
      3 * (‖∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) +
        ‖∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) +
        ‖∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) := by
    intro t
    rw [hsum t, ← add_div, ← add_div, ← mul_div_assoc]
    have hpos : 0 < T ^ 2 + t ^ 2 := by positivity
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have h1 := norm_add₃_le (a := 1 / 2 * (∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)))
      (b := ∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
      (c := ∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    have h2 : ‖(1 / 2 : ℂ) * (∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ =
        1 / 2 * ‖∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
      rw [norm_mul]; norm_num
    rw [h2] at h1
    have n0 := norm_nonneg (1 / 2 * (∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)))
    have na := norm_nonneg (∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    have nb := norm_nonneg (∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    have nc := norm_nonneg (∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    generalize ‖1 / 2 * (∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ = n at *
    generalize ‖∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = a at *
    generalize ‖∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = b at *
    generalize ‖∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = c at *
    have h3 : n ^ 2 ≤ (1 / 2 * a + b + c) ^ 2 := pow_le_pow_left₀ n0 h1 2
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c), sq_nonneg a]
  have hm := intervalIntegral.integral_mono_on huv (hi S' p)
    ((((hi S g).add (hi S h)).add (hi S e)).const_mul 3) fun t _ => key t
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi S g).add (hi S h)) (hi S e),
    intervalIntegral.integral_add (hi S g) (hi S h)] at hm
  exact hm

/-- Both ranges of display 5.2 of P0069 page 43 for a polynomial that is `G/2 + H + E`. -/
theorem int52_three (S' S : Finset ℕ) (p g h e : ℕ → ℂ) {T a Y : ℝ} (hT : 0 < T) (haY : a ≤ Y)
    (hsum : ∀ t : ℝ, ∑ m ∈ S', p m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      1 / 2 * (∑ m ∈ S, g m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, h m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) +
      (∑ m ∈ S, e m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) :
    I52[S', p, T, a, Y] ≤ 3 * (I52[S, g, T, a, Y] + I52[S, h, T, a, Y] + I52[S, e, T, a, Y]) := by
  have h1 := range52_three S' S p g h e hT (neg_le_neg haY) hsum
  have h2 := range52_three S' S p g h e hT haY hsum
  linarith

/-- The polynomial with the zero coefficients has zero 5.2 integral. -/
theorem int52_zero (S : Finset ℕ) (T a Y : ℝ) : I52[S, fun _ : ℕ => (0 : ℂ), T, a, Y] = 0 := by
  simp

/-- Real arithmetic of the assembly of the near and far pieces. -/
theorem main_arith {IH Z In If F MD l k1 k2 e K1 K2 E0 : ℝ} (h3 : IH ≤ 3 * (Z + In + If))
    (hZ : Z = 0) (hF : 0 ≤ F) (hl : 1 ≤ l) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hK1 : 0 ≤ K1)
    (hK2 : 0 ≤ K2) (hE0 : 0 ≤ E0) (hMD : 0 ≤ MD) (he : 0 ≤ e)
    (hn : In ≤ K1 * l ^ k1 * (F + Real.sqrt (F * MD)) + K1 * MD * e)
    (hf : If ≤ K2 * l ^ k2 * (F + Real.sqrt (F * MD)) + K2 * MD * e) :
    IH ≤ (3 * K1 + 3 * K2 + E0) * l ^ (k1 + k2) * (F + Real.sqrt (F * MD)) +
      (3 * K1 + 3 * K2 + E0) * MD * e := by
  have l0 : 0 < l := by linarith
  have h1 : l ^ k1 ≤ l ^ (k1 + k2) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have h2 : l ^ k2 ≤ l ^ (k1 + k2) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hA0 : 0 ≤ l ^ (k1 + k2) := Real.rpow_nonneg l0.le _
  have hs : 0 ≤ Real.sqrt (F * MD) := Real.sqrt_nonneg _
  generalize Real.sqrt (F * MD) = s at *
  generalize l ^ (k1 + k2) = A at *
  generalize l ^ k1 = A1 at *
  generalize l ^ k2 = A2 at *
  have hB : 0 ≤ F + s := by linarith
  have q1 : K1 * A1 * (F + s) ≤ K1 * A * (F + s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK1) hB
  have q2 : K2 * A2 * (F + s) ≤ K2 * A * (F + s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK2) hB
  have p2 : 0 ≤ E0 * A * (F + s) := mul_nonneg (mul_nonneg hE0 hA0) hB
  have p3 : 0 ≤ E0 * MD * e := mul_nonneg (mul_nonneg hE0 hMD) he
  subst hZ
  nlinarith

/-- The main piece of the truncation under display 5.2 of P0069 page 43: the polynomial H with
the multiplier `cutWeight (Y^3) (i + 1/2) m`, the truncated Hilbert transform of the full
polynomial in the height, from its near and far pieces. CONDITIONAL ON `leaf_cut_main_near`
and `leaf_cut_main_far`. -/
theorem cut_main {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        K * Real.log x ^ k *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨K1, k1, hK1, hk1, hnear⟩ := leaf_cut_main_near hε hε8
  obtain ⟨K2, k2, hK2, hk2, hfar⟩ := leaf_cut_main_far hε hε8
  refine ⟨3 * K1 + 3 * K2 + Real.exp 8, k1 + k2, by positivity, by positivity,
    fun x hx q hq hqs c M hc i hi => ?_⟩
  have he8 : Real.exp 8 ≤ x := by linarith
  have hxK1 : K1 ≤ x := by linarith [Real.exp_pos 8]
  have hxK2 : K2 ≤ x := by linarith [Real.exp_pos 8]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) he8
  have hl1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) he8
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have hD : 0 ≤ M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) := by
    positivity
  have hlp : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hT0Y := exp_cuberoot_le_Y hε he8
  have hT10 : Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hT1Y := hT10.trans hT0Y
  have h3 := int52_three (rightInterval ε x) (rightInterval ε x)
    (fun m : ℕ => ((c m * cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun _ : ℕ => (0 : ℂ))
    (fun m : ℕ => ((c m * cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun m : ℕ => ((c m * (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m -
              cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    hT hT0Y
    (fun t => by
      simp only [zero_div, Finset.sum_const_zero, mul_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring)
  have hF := add_nonneg
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (neg_le_neg hT1Y))
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) hT1Y)
  have hn := hnear x hxK1 q hq hqs c M hc i hi
  have hf := hfar x hxK2 q hq hqs c M hc i hi
  exact main_arith h3 (int52_zero _ _ _ _) hF hl1 hk1 hk2 hK1 hK2 (Real.exp_pos 8).le hD
    (Real.exp_pos _).le hn hf

/-- Real arithmetic of the assembly of the three pieces. -/
theorem steps_arith {IP IG IH IE F MD l k e K1 K3 E0 : ℝ} (h3 : IP ≤ 3 * (IG + IH + IE))
    (hG : IG ≤ F) (hF : 0 ≤ F) (hl : 1 ≤ l) (hk : 0 ≤ k) (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3)
    (hE0 : 0 ≤ E0) (hMD : 0 ≤ MD) (he : 0 ≤ e)
    (hH : IH ≤ K1 * l ^ k * (F + Real.sqrt (F * MD)) + K1 * MD * e)
    (hE : IE ≤ K3 * MD * e) :
    IP ≤ (3 + 3 * K1 + 3 * K3 + E0) * l ^ k * (F + Real.sqrt (F * MD)) +
      (3 + 3 * K1 + 3 * K3 + E0) * MD * e := by
  have hA : 1 ≤ l ^ k := Real.one_le_rpow hl hk
  have hs : 0 ≤ Real.sqrt (F * MD) := Real.sqrt_nonneg _
  generalize Real.sqrt (F * MD) = s at *
  generalize l ^ k = A at *
  have hB : 0 ≤ F + s := by linarith
  have hZ : 0 ≤ MD * e := mul_nonneg hMD he
  have hAB : F ≤ A * (F + s) := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hB]
  have p1 : 0 ≤ K3 * (A * (F + s)) := mul_nonneg hK3 (by nlinarith)
  have p2 : 0 ≤ E0 * (A * (F + s)) := mul_nonneg hE0 (by nlinarith)
  have p3 : 0 ≤ E0 * (MD * e) := mul_nonneg hE0 hZ
  nlinarith

/-- The truncation inequality `Fable1129M1Cut.leaf_cut_inequality` under display 5.2 of P0069
page 43, from the steps `cut_main` and `cut_error`: the prefix polynomial is
`G/2 + H + E` at every height, so its 5.2 integral is at most three times the sum of the three.
Same type as the parent LEAF. CONDITIONAL ON the two LEAFs `leaf_cut_main_near` and `leaf_cut_main_far`. -/
theorem leaf_cut_inequality_of_steps {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (c m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (c m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        K * Real.log x ^ k *
          (((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
            (∫ t in (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) +
           Real.sqrt (((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
            (∫ t in (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨K1, k, hK1, hk, hmain⟩ := cut_main hε hε8
  obtain ⟨K3, hK3, herr⟩ := cut_error hε hε8
  refine ⟨3 + 3 * K1 + 3 * K3 + Real.exp 8, k, by positivity, hk,
    fun x hx q hq hqs c M hc i hi => ?_⟩
  have he8 : Real.exp 8 ≤ x := by linarith
  have hxK1 : K1 ≤ x := by linarith [Real.exp_pos 8]
  have hxK3 : K3 ≤ x := by linarith [Real.exp_pos 8]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) he8
  have hl1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) he8
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have hD : 0 ≤ M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) := by
    positivity
  have hlp : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hT0Y := exp_cuberoot_le_Y hε he8
  have hT10 : Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hT1Y := hT10.trans hT0Y
  have h3 := int52_three ((rightInterval ε x).filter (fun m => m ≤ i)) (rightInterval ε x)
    (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun m : ℕ => ((c m * cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun m : ℕ => ((c m * ((if m ≤ i then 1 else 0) - 1 / 2 -
        cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q))
    hT hT0Y
    (fun t => prefix_three_pieces (rightInterval ε x) c
      (cutWeight ((x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2))
      (fun m : ℕ => (1 : DirichletCharacter ℂ q) (m : ZMod q)) i t)
  have hG := range52_mono (rightInterval ε x)
    (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (Y := x ^ (11 / 20 + ε)) hT hT10
  have hF := add_nonneg
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (neg_le_neg hT1Y))
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) hT1Y)
  have hH := hmain x hxK1 q hq hqs c M hc i hi
  have hE := herr x hxK3 q hq hqs c M hc i hi
  exact steps_arith h3 hG hF hl1 hk hK1 hK3 (Real.exp_pos 8).le hD (Real.exp_pos _).le hH hE

example : type_of% @leaf_cut_inequality_of_steps = type_of% @leaf_cut_inequality := rfl

end LeanLab.BHP1997.Fable1129M1CutSteps
