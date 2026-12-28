/-
Shared algebraic bounds for the physical cutoff in P0069 display 5.2, page 43.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1CutCore
import LeanLab.PNTPort.Perron.Cutoff

namespace LeanLab.BHP1997.Fable1129M1CutStepBounds
open Classical Complex DecompC165b DQLeaf518Split Fable1129M1Split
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

end LeanLab.BHP1997.Fable1129M1CutStepBounds

namespace LeanLab.BHP1997.Fable1129M1CutSteps

open MeasureTheory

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

end LeanLab.BHP1997.Fable1129M1CutSteps
