/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2. CLOUD S5, burst fable-20261129, step
m1-cutnear, stacked on Fable1129M1CutSteps.lean.

The pieces under `Fable1129M1CutSteps.leaf_cut_main_near`: `cut_near_tiny` PROVED and the
one LEAF `leaf_cut_near_dyadic`. The near multiplier
`cutWeight (T0/2) N m`, shifts of the height up to `T0/2`, is cut at the shift `Y^(-3)`:
the tiny piece with multiplier `cutWeight (Y^(-3)) N m` holds the removable singularity at
shift 0, and the dyadic piece with the difference of the two multipliers holds the shifts
`Y^(-3) ≤ u ≤ T0/2`, where `1/u` is bounded and no cancellation is needed.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1CutStepBounds

namespace LeanLab.BHP1997.Fable1129M1CutNearProof
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open Fable1129M1Cut Fable1129M1CutStepBounds
open scoped BigOperators
open MeasureTheory

/-- The two ranges `a ≤ |t| ≤ Y` of display 5.2 of P0069 page 43 for the Dirichlet polynomial
with coefficients `c` over `S` on the line 1/2 and the weight `1/(T^2 + t^2)`. -/
local notation "I52[" S ", " c ", " T ", " a ", " Y "]" =>
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

/-- The integrand of the Dirichlet integral is bounded: `|sin(u a)/u| ≤ |a|`, so
`|cutWeight U N m| ≤ U |log(N/m)|` for `U ≥ 0`. The removable singularity at shift 0 of the
truncation under P0069 page 43 display 5.2. -/
theorem cutWeight_abs_le {U : ℝ} (hU : 0 ≤ U) (N : ℝ) (m : ℕ) :
    |cutWeight U N m| ≤ U * |Real.log (N / (m : ℝ))| := by
  unfold cutWeight
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := U) (C := |Real.log (N / (m : ℝ))|)
    (f := fun u : ℝ => Real.sin (u * Real.log (N / (m : ℝ))) / u) (fun u hu => by
      rw [Set.uIoc_of_le hU] at hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
      have := Real.abs_sin_le_abs (x := u * Real.log (N / (m : ℝ)))
      rw [abs_mul, abs_of_pos hu0] at this
      linarith)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hU] at h
  rw [abs_mul]
  have hpi : |1 / Real.pi| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  calc |1 / Real.pi| * |∫ u in (0 : ℝ)..U, Real.sin (u * Real.log (N / (m : ℝ))) / u|
      ≤ 1 * (|Real.log (N / (m : ℝ))| * U) :=
        mul_le_mul hpi h (abs_nonneg _) zero_le_one
    _ = U * |Real.log (N / (m : ℝ))| := by ring

/-- The multiplier of the tiny shifts `u ≤ Y^(-3)` is at most `6/Y^2` for `1 ≤ m ≤ 2Y` and
`i ≤ 2Y`: `|log(N/m)| ≤ 4Y` because `1/(4Y) ≤ N/m ≤ 4Y` with `N = i + 1/2`. -/
theorem tiny_weight_bound {Y : ℝ} (hY : 1 ≤ Y) {i m : ℕ} (hi : i ≤ ⌊2 * Y⌋₊) (hm1 : 1 ≤ m)
    (hm : m ≤ ⌊2 * Y⌋₊) :
    |cutWeight (1 / Y ^ 3) ((i : ℝ) + 1 / 2) m| ≤ 6 / Y ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hiY : (i : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by linarith))
  have hmY : (m : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith))
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hN : (0 : ℝ) < (i : ℝ) + 1 / 2 := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hr : 0 < ((i : ℝ) + 1 / 2) / (m : ℝ) := div_pos hN hm0
  have hup : ((i : ℝ) + 1 / 2) / (m : ℝ) ≤ 4 * Y := by
    rw [div_le_iff₀ hm0]
    nlinarith
  have hlo : (m : ℝ) / ((i : ℝ) + 1 / 2) ≤ 4 * Y := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hlog : |Real.log (((i : ℝ) + 1 / 2) / (m : ℝ))| ≤ 4 * Y := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hm0 hN)
      rw [Real.log_div hm0.ne' hN.ne'] at h1
      rw [Real.log_div hN.ne' hm0.ne']
      linarith
    · have h1 := Real.log_le_sub_one_of_pos hr
      linarith
  have h := cutWeight_abs_le (U := 1 / Y ^ 3) (by positivity) ((i : ℝ) + 1 / 2) m
  calc |cutWeight (1 / Y ^ 3) ((i : ℝ) + 1 / 2) m|
      ≤ 1 / Y ^ 3 * |Real.log (((i : ℝ) + 1 / 2) / (m : ℝ))| := h
    _ ≤ 1 / Y ^ 3 * (4 * Y) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 4 / Y ^ 2 := by field_simp
    _ ≤ 6 / Y ^ 2 := by gcongr; norm_num

/-- The tiny shifts `u ≤ Y^(-3)` of the near piece of the truncation under display 5.2 of
P0069 page 43, without the terms in F: at most `(288 + e^8) M^2 D exp(-L^(1/3)/4)`, by
`tiny_weight_bound`, the trivial bound and `Y ≥ T0`. Same proof as
`Fable1129M1CutSteps.cut_error`. -/
theorem cut_near_tiny_core {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (1 / (x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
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
      ‖((c m * cutWeight (1 / Y ^ 3) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤ |M| * (6 / Y ^ 2) := by
    intro m hm
    have hcm := hc m hm
    unfold rightInterval at hm
    rw [hYdef] at hm
    obtain ⟨hma, hmb⟩ := Finset.mem_Ioc.mp hm
    have hm1 : 1 ≤ m := by omega
    refine ⟨hm1, ?_⟩
    have hw := tiny_weight_bound hY1 hi2 hm1 hmb
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hχ := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) (m : ZMod q)
    have hcM : |c m| ≤ |M| := hcm.trans (le_abs_self _)
    calc |c m| * |cutWeight (1 / Y ^ 3) ((i : ℝ) + 1 / 2) m| *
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


/-- Real arithmetic: a bound by the last term of the parent shape gives the parent shape. -/
theorem tiny_arith {I F MD e K E0 : ℝ} (h0 : I ≤ K * MD * e) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hE0 : 0 ≤ E0) (hMD : 0 ≤ MD) (he : 0 ≤ e) :
    I ≤ (K + E0) * 1 * (F + Real.sqrt (F * MD)) + (K + E0) * MD * e := by
  have hs : 0 ≤ Real.sqrt (F * MD) := Real.sqrt_nonneg _
  have p1 : 0 ≤ (K + E0) * 1 * (F + Real.sqrt (F * MD)) := by positivity
  have p2 : 0 ≤ E0 * MD * e := by positivity
  nlinarith

/-- The tiny shifts `u ≤ Y^(-3)` of the near piece of the truncation under display 5.2 of
P0069 page 43, in the shape of the parent: `cut_near_tiny_core` and `F ≥ 0`. -/
theorem cut_near_tiny {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * cutWeight (1 / (x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) *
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
  obtain ⟨K, hK, h⟩ := cut_near_tiny_core hε hε8
  refine ⟨K + Real.exp 8, 0, by positivity, le_rfl, fun x hx q hq hqs c M hc i hi => ?_⟩
  have he8 : Real.exp 8 ≤ x := by linarith
  have hxK : K ≤ x := by linarith [Real.exp_pos 8]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) he8
  have hl1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) he8
  have hlp : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hT0Y := exp_cuberoot_le_Y hε he8
  have hT10 : Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hT1Y := hT10.trans hT0Y
  have hF := add_nonneg
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) (neg_le_neg hT1Y))
    (integral52_nonneg (rightInterval ε x)
      (fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) hT1Y)
  have h0 := h x hxK q hq hqs c M hc i hi
  have hD : 0 ≤ M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) := by
    positivity
  have he : 0 ≤ Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  rw [Real.rpow_zero]
  exact tiny_arith h0 hF hK (Real.exp_pos 8).le hD he

/-! ### Transplanted private helpers, for this file only

The shift identity and the Cauchy step of display 5.2 of P0069 page 43 live on the branch
`claude/BHP1997-m1-fartop` in `Fable1129M1ShiftIdentity.lean` and `Fable1129M1CauchyStep.lean`,
both axiom-clean there, but neither module is on `main`; they are copied here as private
theorems so that this file stays self-contained. Their statements and proofs are unchanged.
-/

/-- The difference of two truncated Dirichlet integrals is the integral over the range of
shifts between them: `cutWeight U2 N m - cutWeight U1 N m = (1/π) ∫_{U1}^{U2} sin(u log(N/m)) du/u`.
Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1. -/
private theorem cutWeight_diff_eq_integral {U1 U2 : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) (N : ℝ) (m : ℕ) :
    cutWeight U2 N m - cutWeight U1 N m =
      (1 / Real.pi) * ∫ u in U1..U2, Real.sin (u * Real.log (N / (m : ℝ))) / u := by
  have hU2 : 0 < U2 := lt_of_lt_of_le hU1 hU
  unfold cutWeight
  rw [sin_div_integral_eq hU2.le, sin_div_integral_eq hU1.le, ← mul_sub]
  congr 1
  unfold LeanLab.PNTPort.Perron.sineIntegral
  rw [intervalIntegral.integral_interval_sub_left
    (Real.continuous_sinc.intervalIntegrable _ _) (Real.continuous_sinc.intervalIntegrable _ _)]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := U1) (b := U2) Real.sinc
    (Real.log (N / (m : ℝ)))
  rw [smul_eq_mul] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rw [Set.uIcc_of_le hU] at hu
  have hu0 : u ≠ 0 := (lt_of_lt_of_le hU1 hu.1).ne'
  symm
  show Real.sin (u * Real.log (N / (m : ℝ))) / u = _
  rw [div_eq_iff hu0, LeanLab.PNTPort.Perron.mul_sinc_mul_mul, mul_comm]

/-- One term of the shift identity: `sin(u log(N/m)) = ((N/m)^(iu) - (N/m)^(-iu))/(2i)` and
`(N/m)^(iu) m^(-1/2 - it) = N^(iu) m^(-1/2 - i(t + u))`. -/
private theorem term_identity {N : ℝ} (hN : 0 < N) {m : ℕ} (hm : 0 < m) (t u : ℝ) (k : ℂ) :
    ((Real.sin (u * Real.log (N / (m : ℝ))) : ℝ) : ℂ) *
        (k / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (1 / (2 * I)) *
        ((N : ℂ) ^ ((u : ℂ) * I) * (k / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)) -
          (N : ℂ) ^ (-((u : ℂ) * I)) * (k / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I))) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hI : (1 : ℂ) / (2 * I) = -I / 2 := by
    rw [div_eq_div_iff (by simp) (by norm_num)]
    linear_combination (2 : ℂ) * I_sq
  have e1 : (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I) =
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) * (m : ℂ) ^ ((u : ℂ) * I) := by
    rw [← Complex.cpow_add _ _ hm0]; congr 1; push_cast; ring
  have e2 : (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I) =
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) * (m : ℂ) ^ (-((u : ℂ) * I)) := by
    rw [← Complex.cpow_add _ _ hm0]; congr 1; push_cast; ring
  have hA : (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hm0 h.1
  have hlogm : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := (Complex.natCast_log).symm
  have hlogN : Complex.log (N : ℂ) = ((Real.log N : ℝ) : ℂ) := (Complex.ofReal_log hN.le).symm
  have hPQ : ∀ (z w : ℂ), Complex.exp (z * -w) = (Complex.exp (z * w))⁻¹ := by
    intro z w; rw [mul_neg, Complex.exp_neg]
  rw [e1, e2, hI, Complex.cpow_def_of_ne_zero hm0 ((u : ℂ) * I),
    Complex.cpow_def_of_ne_zero hm0 (-((u : ℂ) * I)),
    Complex.cpow_def_of_ne_zero hN0 ((u : ℂ) * I), Complex.cpow_def_of_ne_zero hN0 (-((u : ℂ) * I)),
    hlogm, hlogN, hPQ, hPQ, Real.log_div hN.ne' hmr.ne', Complex.ofReal_sin, Complex.sin]
  have hs1 : Complex.exp (-((u * (Real.log N - Real.log m) : ℝ) : ℂ) * I) =
      (Complex.exp (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I)))⁻¹ *
        Complex.exp (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  have hs2 : Complex.exp (((u * (Real.log N - Real.log m) : ℝ) : ℂ) * I) =
      Complex.exp (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I)) *
        (Complex.exp (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hs1, hs2]
  have hP := Complex.exp_ne_zero (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I))
  have hQ := Complex.exp_ne_zero (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I))
  generalize Complex.exp (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I)) = P at hP ⊢
  generalize Complex.exp (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I)) = Q at hQ ⊢
  generalize (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = A at hA ⊢
  field_simp
  ring

/-- The SHIFT IDENTITY under display 5.2 of P0069 page 43: the Dirichlet polynomial with the
multiplier `cutWeight U2 N m - cutWeight U1 N m` is `1/(2πi)` times the integral over the
shifts `U1 ≤ u ≤ U2` of `(N^(iu) G(t + u) - N^(-iu) G(t - u))/u`, where
`G(s) = ∑ c(m) χ(m) m^(-1/2 - is)`. Titchmarsh, The Theory of the Riemann Zeta Function,
Lemma 3.12; Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1. -/
private theorem shift_identity {U1 U2 N : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) (hN : 0 < N)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (χ : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ S, (((c m * (cutWeight U2 N m - cutWeight U1 N m) : ℝ) : ℂ) * χ m) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      1 / (2 * (Real.pi : ℂ) * I) * ∫ u in U1..U2,
        ((N : ℂ) ^ ((u : ℂ) * I) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)) -
          (N : ℂ) ^ (-((u : ℂ) * I)) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I))) /
          (u : ℂ) := by
  have h2I : (2 * I) * (1 / (2 * I)) = (1 : ℂ) := by
    rw [mul_one_div, div_self (by simp)]
  have hint : ∀ m : ℕ, IntervalIntegrable (fun u : ℝ => (2 * I) *
      (((Real.sin (u * Real.log (N / (m : ℝ))) / u : ℝ) : ℂ) *
        (((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)))) volume U1 U2 := by
    intro m
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hU]
    refine continuousOn_const.mul
      ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
    exact ContinuousOn.div (by fun_prop) continuousOn_id
      (fun u hu => (lt_of_lt_of_le hU1 hu.1).ne')
  have hR : ∀ u : ℝ,
      ((N : ℂ) ^ ((u : ℂ) * I) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)) -
          (N : ℂ) ^ (-((u : ℂ) * I)) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I))) /
          (u : ℂ) =
        ∑ m ∈ S, (2 * I) * (((Real.sin (u * Real.log (N / (m : ℝ))) / u : ℝ) : ℂ) *
          (((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) := by
    intro u
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hX : ∀ X v : ℂ, X / v = 2 * I * ((1 / (2 * I) * X) / v) := by
      intro X v; rw [mul_div_assoc, ← mul_assoc, h2I, one_mul]
    rw [Complex.ofReal_div, div_mul_eq_mul_div, term_identity hN (hS m hm) t u]
    exact hX _ _
  rw [intervalIntegral.integral_congr (fun u _ => hR u),
    intervalIntegral.integral_finsetSum (fun m _ => hint m), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
  have hA : (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hm0 h.1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, cutWeight_diff_eq_integral hU1 hU]
  generalize (∫ u in U1..U2, Real.sin (u * Real.log (N / (m : ℝ))) / u) = J
  push_cast
  generalize (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = A at hA ⊢
  have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp

/-- Cauchy Schwarz with the measure `du / u` on one block of shifts: for `0 < U1 ≤ U2`
and continuous `g`, `‖∫_{U1}^{U2} g(u)/u du‖^2 ≤ log (U2/U1) * ∫_{U1}^{U2} ‖g(u)‖^2 / u du`. -/
private theorem shift_block_norm_sq_le {U1 U2 : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) {g : ℝ → ℂ}
    (hg : Continuous g) :
    ‖∫ u in U1..U2, g u / (u : ℂ)‖ ^ 2
      ≤ Real.log (U2 / U1) * ∫ u in U1..U2, ‖g u‖ ^ 2 / u := by
  rcases hU.eq_or_lt with rfl | hlt
  · simp
  have hpos : ∀ u ∈ Set.uIcc U1 U2, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hU] at hu; exact lt_of_lt_of_le hU1 hu.1
  have hinvc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc U1 U2) :=
    fun u hu => (continuousAt_inv₀ (hpos u hu).ne').continuousWithinAt
  have hL : ∫ u in U1..U2, u⁻¹ = Real.log (U2 / U1) :=
    integral_inv_of_pos hU1 (hU1.trans_le hU)
  have hL0 : 0 < Real.log (U2 / U1) := Real.log_pos (by rw [lt_div_iff₀ hU1]; simpa using hlt)
  have hn : Continuous fun u => ‖g u‖ := hg.norm
  have hiA : IntervalIntegrable (fun u => ‖g u‖ * u⁻¹) volume U1 U2 :=
    (hn.continuousOn.mul hinvc).intervalIntegrable
  have hiB : IntervalIntegrable (fun u => ‖g u‖ ^ 2 * u⁻¹) volume U1 U2 :=
    ((hn.pow 2).continuousOn.mul hinvc).intervalIntegrable
  have hiL : IntervalIntegrable (fun u : ℝ => u⁻¹) volume U1 U2 := hinvc.intervalIntegrable
  have h1 : ‖∫ u in U1..U2, g u / (u : ℂ)‖ ≤ ∫ u in U1..U2, ‖g u‖ * u⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hU).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp [div_eq_mul_inv, abs_of_pos (hpos u hu)]
  have hB' : ∫ u in U1..U2, ‖g u‖ ^ 2 / u = ∫ u in U1..U2, ‖g u‖ ^ 2 * u⁻¹ := by
    simp [div_eq_mul_inv]
  rw [hB']
  generalize hA : ∫ u in U1..U2, ‖g u‖ * u⁻¹ = A at h1
  generalize hB : ∫ u in U1..U2, ‖g u‖ ^ 2 * u⁻¹ = B
  generalize hLL : Real.log (U2 / U1) = L at hL hL0
  have hquad : ∀ c : ℝ, 0 ≤ B - 2 * c * A + c ^ 2 * L := by
    intro c
    have h0 : 0 ≤ ∫ u in U1..U2, (‖g u‖ ^ 2 * u⁻¹ - 2 * c * (‖g u‖ * u⁻¹) + c ^ 2 * u⁻¹) := by
      refine intervalIntegral.integral_nonneg hU fun u hu => ?_
      have hu0 : 0 < u := lt_of_lt_of_le hU1 hu.1
      have e : ‖g u‖ ^ 2 * u⁻¹ - 2 * c * (‖g u‖ * u⁻¹) + c ^ 2 * u⁻¹
          = (‖g u‖ - c) ^ 2 * u⁻¹ := by ring
      rw [e]; positivity
    rw [intervalIntegral.integral_add (hiB.sub (hiA.const_mul _)) (hiL.const_mul _),
      intervalIntegral.integral_sub hiB (hiA.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hL, hA, hB] at h0
    exact h0
  have hsq : ‖∫ u in U1..U2, g u / (u : ℂ)‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hsq.trans ?_
  have h2 := hquad (A / L)
  have e : B - 2 * (A / L) * A + (A / L) ^ 2 * L = B - A ^ 2 / L := by
    field_simp; ring
  rw [e] at h2
  have h3 : A ^ 2 / L ≤ B := by linarith
  rw [div_le_iff₀ hL0] at h3
  linarith

/-- Cauchy Schwarz on a block for a difference of two unimodular twists: if
`X = (1/(2πi)) ∫_{U1}^{U2} (p(u) a(u) - q(u) b(u)) du/u` with `|p| = |q| = 1`, then
`|X|^2 ≤ (1/(2π^2)) log (U2/U1) ∫_{U1}^{U2} (|a(u)|^2 + |b(u)|^2) du/u`. -/
private theorem twisted_block_norm_sq_le {U1 U2 : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2)
    {a b p q : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (hq : Continuous q) (hp1 : ∀ u, ‖p u‖ = 1) (hq1 : ∀ u, ‖q u‖ = 1) {X : ℂ}
    (hX : X = 1 / (2 * (Real.pi : ℂ) * I) * ∫ u in U1..U2, (p u * a u - q u * b u) / (u : ℂ)) :
    ‖X‖ ^ 2 ≤ 1 / (2 * Real.pi ^ 2) * (Real.log (U2 / U1) *
      ∫ u in U1..U2, (‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u) := by
  have hg : Continuous fun u => p u * a u - q u * b u := (hp.mul ha).sub (hq.mul hb)
  have hcs := shift_block_norm_sq_le hU1 hU hg
  have hinvc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc U1 U2) := by
    intro u hu
    rw [Set.uIcc_of_le hU] at hu
    exact (continuousAt_inv₀ (lt_of_lt_of_le hU1 hu.1).ne').continuousWithinAt
  have hi1 : IntervalIntegrable (fun u => ‖p u * a u - q u * b u‖ ^ 2 / u) volume U1 U2 := by
    simp only [div_eq_mul_inv]
    exact ((hg.norm.pow 2).continuousOn.mul hinvc).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u => 2 * ((‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u)) volume U1 U2 := by
    simp only [div_eq_mul_inv]
    exact (continuousOn_const.mul
      (((ha.norm.pow 2).add (hb.norm.pow 2)).continuousOn.mul hinvc)).intervalIntegrable
  have hmono : ∫ u in U1..U2, ‖p u * a u - q u * b u‖ ^ 2 / u
      ≤ ∫ u in U1..U2, 2 * ((‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u) := by
    refine intervalIntegral.integral_mono_on hU hi1 hi2 fun u hu => ?_
    have hu0 : 0 < u := lt_of_lt_of_le hU1 hu.1
    have h1 : ‖p u * a u - q u * b u‖ ≤ ‖a u‖ + ‖b u‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, hp1, hq1, one_mul, one_mul]
    have h2 : ‖p u * a u - q u * b u‖ ^ 2 ≤ 2 * (‖a u‖ ^ 2 + ‖b u‖ ^ 2) := by
      nlinarith [norm_nonneg (p u * a u - q u * b u), norm_nonneg (a u), norm_nonneg (b u),
        sq_nonneg (‖a u‖ - ‖b u‖)]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 hu0.le
  rw [intervalIntegral.integral_const_mul] at hmono
  have hlog : 0 ≤ Real.log (U2 / U1) :=
    Real.log_nonneg (by rw [le_div_iff₀ hU1]; simpa using hU)
  have hc : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ^ 2 = 1 / (4 * Real.pi ^ 2) := by
    simp [abs_of_pos Real.pi_pos]; ring
  rw [hX, norm_mul, mul_pow, hc]
  have hpi : (0 : ℝ) < 1 / (4 * Real.pi ^ 2) := by positivity
  calc 1 / (4 * Real.pi ^ 2) * ‖∫ u in U1..U2, (p u * a u - q u * b u) / (u : ℂ)‖ ^ 2
      ≤ 1 / (4 * Real.pi ^ 2) * (Real.log (U2 / U1) *
          (2 * ∫ u in U1..U2, (‖a u‖ ^ 2 + ‖b u‖ ^ 2) / u)) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hmono hlog)) hpi.le
    _ = _ := by ring

/-- The Cauchy step applied to the shift identity, P0069 page 43 display 5.2: the squared
norm of the polynomial cut to the block `[U1, U2]` is at most
`(1/(2π^2)) log (U2/U1) ∫_{U1}^{U2} (|G(t+u)|^2 + |G(t-u)|^2) du/u`, with
`G(s) = ∑ c(m) χ(m) m^(-1/2 - is)`. -/
private theorem cut_block_norm_sq_le {U1 U2 N : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) (hN : 0 < N)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (χ : ℕ → ℂ) (t : ℝ) :
    ‖∑ m ∈ S, (((c m * (cutWeight U2 N m - cutWeight U1 N m) : ℝ) : ℂ) * χ m) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      1 / (2 * Real.pi ^ 2) * (Real.log (U2 / U1) * ∫ u in U1..U2,
        (‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)‖ ^ 2 +
          ‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ^ 2)
          / u) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hG : ∀ f : ℝ → ℝ, Continuous f → Continuous fun u : ℝ =>
      ∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((f u : ℝ) : ℂ) * I) := by
    intro f hf
    refine continuous_finsetSum _ fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
    refine Continuous.div continuous_const (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      fun u => ?_
    rw [Complex.cpow_def_of_ne_zero hm0]; exact Complex.exp_ne_zero _
  have hn : ∀ z : ℂ, z.re = 0 → ‖(N : ℂ) ^ z‖ = 1 := by
    intro z hz
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN, hz, Real.rpow_zero]
  exact twisted_block_norm_sq_le hU1 hU (hG (fun u => t + u) (by fun_prop))
    (hG (fun u => t - u) (by fun_prop))
    (p := fun u : ℝ => (N : ℂ) ^ ((u : ℂ) * I)) (q := fun u : ℝ => (N : ℂ) ^ (-((u : ℂ) * I)))
    (Continuous.const_cpow (by fun_prop) (Or.inl hNc))
    (Continuous.const_cpow (by fun_prop) (Or.inl hNc))
    (fun u => hn _ (by simp)) (fun u => hn _ (by simp))
    (shift_identity hU1 hU hN S hS c χ t)


/-! ### Auxiliary lemmas for the dyadic shifts of the near piece

Everything below is private to this file: the shift identity, the Cauchy step and the
elementary integral estimates that turn display 5.2 of P0069 page 43 for the near piece
into the shape of the parent. -/

/-- The Dirichlet polynomial `G` of display 5.2 is continuous in the height. -/
private theorem dirichletPoly_continuous (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m)
    (c : ℕ → ℝ) (χ : ℕ → ℂ) :
    Continuous fun v : ℝ =>
      ∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (v : ℂ) * I) := by
  refine continuous_finsetSum _ fun m hm => ?_
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
  refine Continuous.div continuous_const (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
    fun u => ?_
  rw [Complex.cpow_def_of_ne_zero hm0]
  exact Complex.exp_ne_zero _

/-- Fubini for two interval integrals; the bound is needed only on the open rectangle. -/
private theorem swap_two {f : ℝ → ℝ → ℝ} {M lo hi c d : ℝ} (h1 : lo ≤ hi) (h2 : c ≤ d)
    (hm : Measurable fun p : ℝ × ℝ => f p.1 p.2)
    (hM : ∀ x ∈ Set.Ioc lo hi, ∀ y ∈ Set.Ioc c d, ‖f x y‖ ≤ M) (hM0 : 0 ≤ M) :
    (∫ a in lo..hi, ∫ b in c..d, f a b) = ∫ b in c..d, ∫ a in lo..hi, f a b := by
  have hmem : ∀ᵐ p ∂((volume.restrict (Set.Ioc lo hi)).prod (volume.restrict (Set.Ioc c d))),
      p ∈ Set.Ioc lo hi ×ˢ Set.Ioc c d := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hInt : Integrable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Set.Ioc lo hi)).prod (volume.restrict (Set.Ioc c d))) := by
    refine (integrable_const (M : ℝ)).mono hm.aestronglyMeasurable ?_
    filter_upwards [hmem] with p hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM0]
    exact hM p.1 hp1 p.2 hp2
  simp only [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2]
  exact MeasureTheory.integral_integral_swap hInt

/-- The weight `1/(T^2+t^2)` at `t` is at most `9/4` times its value at a shifted height
`v` with `|v| ≤ 3|t|/2`. -/
private theorem weight_compare {T2 t v : ℝ} (hT2 : 0 < T2) (h : |v| ≤ 3 * |t| / 2) :
    1 / (T2 ^ 2 + t ^ 2) ≤ (9 / 4) * (1 / (T2 ^ 2 + v ^ 2)) := by
  have ht2 : 0 < T2 ^ 2 + t ^ 2 := by positivity
  have hv2 : 0 < T2 ^ 2 + v ^ 2 := by positivity
  have hsq : v ^ 2 ≤ (9 / 4) * t ^ 2 := by
    nlinarith [sq_abs v, sq_abs t, abs_nonneg v, abs_nonneg t]
  have key : 1 / (T2 ^ 2 + t ^ 2) ≤ 9 / (4 * (T2 ^ 2 + v ^ 2)) := by
    rw [div_le_div_iff₀ ht2 (by positivity)]
    nlinarith
  calc 1 / (T2 ^ 2 + t ^ 2) ≤ 9 / (4 * (T2 ^ 2 + v ^ 2)) := key
    _ = (9 / 4) * (1 / (T2 ^ 2 + v ^ 2)) := by field_simp

/-- The shifted squared norm, upper sign: the `t`-integral of `|G(t+u)|^2` with the weight
at `t` is at most `9/4` times the `v`-integral of `|G(v)|^2` with the weight at `v`, over the
larger interval `[a+U1, b+T0/2]`. -/
private theorem shifted_sq_add_le {G : ℝ → ℂ} {T2 T0 U1 a b u : ℝ}
    (hT2 : 0 < T2) (hT0 : 2 ≤ T0) (hU1 : 0 < U1) (hU2 : U1 ≤ T0 / 2)
    (hu : u ∈ Set.Icc U1 (T0 / 2))
    (hab : a ≤ b) (hbig : ∀ t ∈ Set.uIcc a b, T0 ≤ |t|) (hGc : Continuous G) :
    (∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2)
      ≤ (9 / 4) * ∫ v in (a + U1)..(b + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) := by
  obtain ⟨huLo, huHi⟩ := hu
  have hpt : ∀ t ∈ Set.Icc a b,
      (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2
        ≤ (9 / 4) * (‖G (t + u)‖ ^ 2 / (T2 ^ 2 + (t + u) ^ 2)) := by
    intro t ht
    have htbig : T0 ≤ |t| := hbig t (by rw [Set.uIcc_of_le hab]; exact ht)
    have hu2 : |u| ≤ T0 / 2 := by rw [abs_of_pos (lt_of_lt_of_le hU1 huLo)]; exact huHi
    have hv : |t + u| ≤ 3 * |t| / 2 := by
      have h1 : |t + u| ≤ |t| + |u| := abs_add_le t u
      have h2 : |t| + |u| ≤ |t| + T0 / 2 := by linarith
      have h3 : |t| + T0 / 2 ≤ |t| + |t| / 2 := by linarith
      linarith
    have hw := weight_compare (T2 := T2) hT2 hv
    calc (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2
        ≤ ((9 / 4) * (1 / (T2 ^ 2 + (t + u) ^ 2))) * ‖G (t + u)‖ ^ 2 := by gcongr
      _ = (9 / 4) * (‖G (t + u)‖ ^ 2 / (T2 ^ 2 + (t + u) ^ 2)) := by ring
  have hcont1 : Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2 := by
    have h1 : Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) :=
      continuous_const.div (by fun_prop) (fun t => by positivity)
    exact h1.mul (((hGc.comp (continuous_id.add continuous_const)).norm).pow 2)
  have hcont2 : Continuous fun t : ℝ =>
      (9 / 4) * (‖G (t + u)‖ ^ 2 / (T2 ^ 2 + (t + u) ^ 2)) := by
    have h1 : Continuous fun t : ℝ => ‖G (t + u)‖ ^ 2 :=
      ((hGc.comp (continuous_id.add continuous_const)).norm).pow 2
    have h2 : Continuous fun t : ℝ => (T2 ^ 2 + (t + u) ^ 2) := by fun_prop
    exact continuous_const.mul (h1.div h2 (fun t => by positivity))
  have hi1 : IntervalIntegrable (fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2) volume a b :=
    hcont1.intervalIntegrable a b
  have hi2 : IntervalIntegrable
      (fun t : ℝ => (9 / 4) * (‖G (t + u)‖ ^ 2 / (T2 ^ 2 + (t + u) ^ 2))) volume a b :=
    hcont2.intervalIntegrable a b
  have hstep := intervalIntegral.integral_mono_on hab hi1 hi2 hpt
  rw [intervalIntegral.integral_const_mul] at hstep
  refine hstep.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 9 / 4)
  rw [intervalIntegral.integral_comp_add_right
    (f := fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) u]
  have hden : Continuous fun v : ℝ => (T2 ^ 2 + v ^ 2) := by fun_prop
  have hcontv : Continuous fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) :=
    (hGc.norm.pow 2).div hden (fun v => by positivity)
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
  · filter_upwards with v
    positivity
  · exact hcontv.intervalIntegrable _ _

/-- The shifted squared norm, lower sign: same, over `[a-U2, b-U1]`. -/
private theorem shifted_sq_sub_le {G : ℝ → ℂ} {T2 T0 U1 a b u : ℝ}
    (hT2 : 0 < T2) (hT0 : 2 ≤ T0) (hU1 : 0 < U1) (hU2 : U1 ≤ T0 / 2)
    (hu : u ∈ Set.Icc U1 (T0 / 2))
    (hab : a ≤ b) (hbig : ∀ t ∈ Set.uIcc a b, T0 ≤ |t|) (hGc : Continuous G) :
    (∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2)
      ≤ (9 / 4) * ∫ v in (a - T0 / 2)..(b - U1), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) := by
  obtain ⟨huLo, huHi⟩ := hu
  have hpt : ∀ t ∈ Set.Icc a b,
      (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2
        ≤ (9 / 4) * (‖G (t - u)‖ ^ 2 / (T2 ^ 2 + (t - u) ^ 2)) := by
    intro t ht
    have htbig : T0 ≤ |t| := hbig t (by rw [Set.uIcc_of_le hab]; exact ht)
    have hu2 : |u| ≤ T0 / 2 := by rw [abs_of_pos (lt_of_lt_of_le hU1 huLo)]; exact huHi
    have hv : |t - u| ≤ 3 * |t| / 2 := by
      have h1 : |t - u| ≤ |t| + |u| := by
        simpa [sub_eq_add_neg] using abs_add_le t (-u)
      have h2 : |t| + |u| ≤ |t| + T0 / 2 := by linarith
      have h3 : |t| + T0 / 2 ≤ |t| + |t| / 2 := by linarith
      linarith
    have hw := weight_compare (T2 := T2) hT2 hv
    calc (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2
        ≤ ((9 / 4) * (1 / (T2 ^ 2 + (t - u) ^ 2))) * ‖G (t - u)‖ ^ 2 := by gcongr
      _ = (9 / 4) * (‖G (t - u)‖ ^ 2 / (T2 ^ 2 + (t - u) ^ 2)) := by ring
  have hcont1 : Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2 := by
    have h1 : Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) :=
      continuous_const.div (by fun_prop) (fun t => by positivity)
    exact h1.mul (((hGc.comp (continuous_id.sub continuous_const)).norm).pow 2)
  have hcont2 : Continuous fun t : ℝ =>
      (9 / 4) * (‖G (t - u)‖ ^ 2 / (T2 ^ 2 + (t - u) ^ 2)) := by
    have h1 : Continuous fun t : ℝ => ‖G (t - u)‖ ^ 2 :=
      ((hGc.comp (continuous_id.sub continuous_const)).norm).pow 2
    have h2 : Continuous fun t : ℝ => (T2 ^ 2 + (t - u) ^ 2) := by fun_prop
    exact continuous_const.mul (h1.div h2 (fun t => by positivity))
  have hi1 : IntervalIntegrable (fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2) volume a b :=
    hcont1.intervalIntegrable a b
  have hi2 : IntervalIntegrable
      (fun t : ℝ => (9 / 4) * (‖G (t - u)‖ ^ 2 / (T2 ^ 2 + (t - u) ^ 2))) volume a b :=
    hcont2.intervalIntegrable a b
  have hstep := intervalIntegral.integral_mono_on hab hi1 hi2 hpt
  rw [intervalIntegral.integral_const_mul] at hstep
  refine hstep.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 9 / 4)
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) u]
  have hden : Continuous fun v : ℝ => (T2 ^ 2 + v ^ 2) := by fun_prop
  have hcontv : Continuous fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) :=
    (hGc.norm.pow 2).div hden (fun v => by positivity)
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
  · filter_upwards with v
    positivity
  · exact hcontv.intervalIntegrable _ _


/-- The near piece of display 5.2 on one side of the height: after Cauchy's inequality in the
shift `u`, the exchange of the two integrals and the `9/4` comparison of the weights, the
`t`-integral of the squared polynomial with the multiplier `cutWeight U2 - cutWeight U1` is at
most `log(U2/U1)` times `9/4` times the two shifted `v`-integrals. -/
private theorem shifted_integral_le {G : ℝ → ℂ} {T2 T0 U1 a b B : ℝ}
    (hT2 : 0 < T2) (hT0 : 2 ≤ T0) (hU1 : 0 < U1) (hU2 : U1 ≤ T0 / 2)
    (hab : a ≤ b) (hbig : ∀ t ∈ Set.uIcc a b, T0 ≤ |t|) (hGc : Continuous G)
    (hB : ∀ v, ‖G v‖ ≤ B) (hB0 : 0 ≤ B) :
    (∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) *
        (∫ u in U1..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u))
      ≤ Real.log ((T0 / 2) / U1) *
          ((9 / 4) * ((∫ v in (a + U1)..(b + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) +
            (∫ v in (a - T0 / 2)..(b - U1), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)))) := by
  set I1 : ℝ := ∫ v in (a + U1)..(b + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hI1
  set I2 : ℝ := ∫ v in (a - T0 / 2)..(b - U1), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hI2
  have hU2pos : 0 < T0 / 2 := by linarith
  -- (1) pull the weight inside the shift integral
  have hstep1 : (∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) *
        (∫ u in U1..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u))
      = ∫ t in a..b, ∫ u in U1..(T0 / 2),
          (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact (intervalIntegral.integral_const_mul _ _).symm
  rw [hstep1]
  -- (2) exchange the two integrals
  have hmeas : Measurable fun p : ℝ × ℝ =>
      (1 / (T2 ^ 2 + p.1 ^ 2)) * ((‖G (p.1 + p.2)‖ ^ 2 + ‖G (p.1 - p.2)‖ ^ 2) / p.2) := by
    have h1 : Measurable fun p : ℝ × ℝ => ‖G (p.1 + p.2)‖ ^ 2 :=
      ((hGc.comp (continuous_fst.add continuous_snd)).norm.pow 2).measurable
    have h2 : Measurable fun p : ℝ × ℝ => ‖G (p.1 - p.2)‖ ^ 2 :=
      ((hGc.comp (continuous_fst.sub continuous_snd)).norm.pow 2).measurable
    have h3 : Measurable fun p : ℝ × ℝ => (1 / (T2 ^ 2 + p.1 ^ 2)) :=
      measurable_const.div (measurable_const.add (continuous_fst.pow 2).measurable)
    exact h3.mul ((h1.add h2).div measurable_snd)
  have hbd : ∀ x ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc U1 (T0 / 2),
      ‖(1 / (T2 ^ 2 + x ^ 2)) * ((‖G (x + y)‖ ^ 2 + ‖G (x - y)‖ ^ 2) / y)‖
        ≤ 2 * B ^ 2 / (T2 ^ 2 * U1) := by
    intro x _ y hy
    have hy0 : 0 < y := lt_trans hU1 hy.1
    have hyU : U1 ≤ y := hy.1.le
    have hxT2 : 0 < T2 ^ 2 + x ^ 2 := by positivity
    have h1 : 1 / (T2 ^ 2 + x ^ 2) ≤ 1 / T2 ^ 2 := by
      rw [div_le_div_iff₀ hxT2 (by positivity)]
      linarith [sq_nonneg x]
    have h2 : (‖G (x + y)‖ ^ 2 + ‖G (x - y)‖ ^ 2) / y ≤ 2 * B ^ 2 / U1 := by
      rw [div_le_div_iff₀ hy0 (by positivity)]
      have h3 : ‖G (x + y)‖ ^ 2 ≤ B ^ 2 := by
        have h4 := hB (x + y); nlinarith [norm_nonneg (G (x + y))]
      have h5 : ‖G (x - y)‖ ^ 2 ≤ B ^ 2 := by
        have h4 := hB (x - y); nlinarith [norm_nonneg (G (x - y))]
      have h6 : ‖G (x + y)‖ ^ 2 + ‖G (x - y)‖ ^ 2 ≤ 2 * B ^ 2 := by linarith
      have h7 : (‖G (x + y)‖ ^ 2 + ‖G (x - y)‖ ^ 2) * U1 ≤ (2 * B ^ 2) * U1 :=
        mul_le_mul_of_nonneg_right h6 hU1.le
      have h8 : (2 * B ^ 2) * U1 ≤ (2 * B ^ 2) * y :=
        mul_le_mul_of_nonneg_left hyU (by positivity)
      nlinarith [h7, h8]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / (T2 ^ 2 + x ^ 2)) * ((‖G (x + y)‖ ^ 2 + ‖G (x - y)‖ ^ 2) / y)
        ≤ (1 / T2 ^ 2) * (2 * B ^ 2 / U1) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * B ^ 2 / (T2 ^ 2 * U1) := by field_simp
  rw [swap_two hab hU2 hmeas hbd (by positivity)]
  -- (3) pointwise bound of the `u`-integrand
  have hfa : ∀ u : ℝ, Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2 := by
    intro u
    have h1 : Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) :=
      continuous_const.div (by fun_prop) (fun t => by positivity)
    exact h1.mul (((hGc.comp (continuous_id.add continuous_const)).norm).pow 2)
  have hfb : ∀ u : ℝ, Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2 := by
    intro u
    have h1 : Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) :=
      continuous_const.div (by fun_prop) (fun t => by positivity)
    exact h1.mul (((hGc.comp (continuous_id.sub continuous_const)).norm).pow 2)
  have hinner : ∀ u ∈ Set.Icc U1 (T0 / 2),
      (∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u))
        ≤ ((9 / 4) * (I1 + I2)) * (1 / u) := by
    intro u hu
    obtain ⟨huLo, huHi⟩ := hu
    have hu0 : 0 < u := lt_of_lt_of_le hU1 huLo
    have hsplit : (∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u))
        = (1 / u) * ((∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2)
            + (∫ t in a..b, (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2)) := by
      have hpt : ∀ t : ℝ, (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u)
          = (1 / u) * ((1 / (T2 ^ 2 + t ^ 2)) * ‖G (t + u)‖ ^ 2
              + (1 / (T2 ^ 2 + t ^ 2)) * ‖G (t - u)‖ ^ 2) := by
        intro t; field_simp
      simp only [hpt]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hfa u).intervalIntegrable a b)
          ((hfb u).intervalIntegrable a b)]
    rw [hsplit, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0:ℝ) ≤ 1 / u)
    have h1 := shifted_sq_add_le hT2 hT0 hU1 hU2 ⟨huLo, huHi⟩ hab hbig hGc
    have h2 := shifted_sq_sub_le hT2 hT0 hU1 hU2 ⟨huLo, huHi⟩ hab hbig hGc
    rw [hI1, hI2]
    linarith
  -- (4) integrate the pointwise bound in `u`
  have hPsi : Continuous fun u : ℝ => ∫ t in a..b,
      (1 / (T2 ^ 2 + t ^ 2)) * (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
    have h1 : Continuous fun p : ℝ × ℝ => (1 / (T2 ^ 2 + p.2 ^ 2)) :=
      continuous_const.div (by fun_prop) (fun p => by positivity)
    have h2 : Continuous fun p : ℝ × ℝ => ‖G (p.2 + p.1)‖ ^ 2 :=
      ((hGc.comp (continuous_snd.add continuous_fst)).norm).pow 2
    have h3 : Continuous fun p : ℝ × ℝ => ‖G (p.2 - p.1)‖ ^ 2 :=
      ((hGc.comp (continuous_snd.sub continuous_fst)).norm).pow 2
    exact h1.mul (h2.add h3)
  have hinv : ContinuousOn (fun u : ℝ => (1 / u)) (Set.uIcc U1 (T0 / 2)) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro u hu
    rw [Set.uIcc_of_le hU2] at hu
    exact (lt_of_lt_of_le hU1 hu.1).ne'
  have hPhi : ContinuousOn (fun u : ℝ => ∫ t in a..b,
      (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u))
      (Set.uIcc U1 (T0 / 2)) := by
    refine ContinuousOn.congr (hinv.mul hPsi.continuousOn) ?_
    intro u hu
    have hu0 : u ≠ 0 := by
      rw [Set.uIcc_of_le hU2] at hu
      exact (lt_of_lt_of_le hU1 hu.1).ne'
    simp only [Pi.mul_apply]
    have hpt : ∀ t : ℝ, (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u)
        = (1 / u) * ((1 / (T2 ^ 2 + t ^ 2)) * (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2)) := by
      intro t; field_simp
    simp only [hpt]
    exact intervalIntegral.integral_const_mul _ _
  have hIntPhi : IntervalIntegrable (fun u : ℝ => ∫ t in a..b,
      (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u))
      volume U1 (T0 / 2) := hPhi.intervalIntegrable
  have hIntRhs : IntervalIntegrable
      (fun u : ℝ => ((9 / 4) * (I1 + I2)) * (1 / u)) volume U1 (T0 / 2) := by
    have hc : ContinuousOn (fun u : ℝ => ((9 / 4) * (I1 + I2)) * (1 / u))
        (Set.uIcc U1 (T0 / 2)) := by
      refine ContinuousOn.const_mul ?_ _
      exact hinv
    exact hc.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hU2 hIntPhi hIntRhs hinner
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  have hlog : (∫ u in U1..(T0 / 2), (1 / u : ℝ)) = Real.log ((T0 / 2) / U1) := by
    rw [← integral_inv_of_pos hU1 hU2pos]
    exact intervalIntegral.integral_congr (fun u _ => by simp [one_div])
  rw [hlog]
  ring

/-- The sum of `1/sqrt m` over the short interval `(Y, 2Y]` is at most `2 sqrt Y`. -/
private theorem sum_inv_sqrt_le {ε x : ℝ} (hY1 : 1 ≤ x ^ (11 / 20 + ε)) :
    ∑ m ∈ rightInterval ε x, 1 / Real.sqrt m ≤ 2 * Real.sqrt (x ^ (11 / 20 + ε)) := by
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := by linarith
  have hmem : ∀ m ∈ rightInterval ε x, Y ≤ (m : ℝ) := by
    intro m hm
    have h : ⌊Y⌋₊ < m := (Finset.mem_Ioc.mp hm).1
    have h3 : ⌊Y⌋₊ + 1 ≤ m := h
    have h4 : ((⌊Y⌋₊ : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h3
    have h2 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    linarith
  have hterm : ∀ m ∈ rightInterval ε x, 1 / Real.sqrt m ≤ 1 / Real.sqrt Y := by
    intro m hm
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le hY0 (hmem m hm)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hY0) (Real.sqrt_le_sqrt (hmem m hm))
  have hcard : ((rightInterval ε x).card : ℝ) ≤ 2 * Y := by
    have h1 : (rightInterval ε x).card = ⌊2 * Y⌋₊ - ⌊Y⌋₊ := by
      rw [hYdef, rightInterval, Nat.card_Ioc]
    have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h3 : ((⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_le (⌊2 * Y⌋₊) (⌊Y⌋₊)
    rw [h1]
    linarith
  calc ∑ m ∈ rightInterval ε x, 1 / Real.sqrt m
      ≤ ∑ _m ∈ rightInterval ε x, 1 / Real.sqrt Y := Finset.sum_le_sum hterm
    _ = ((rightInterval ε x).card : ℝ) * (1 / Real.sqrt Y) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Y * (1 / Real.sqrt Y) := by
        apply mul_le_mul_of_nonneg_right hcard
        positivity
    _ = 2 * Real.sqrt Y := by
        field_simp
        rw [Real.sq_sqrt hY0.le]

/-- The trivial bound for the Dirichlet polynomial of display 5.2. -/
private theorem dirichletPoly_norm_le (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m)
    (c : ℕ → ℝ) (χ : ℕ → ℂ) (hχ : ∀ m, ‖χ m‖ ≤ 1) (v : ℝ) :
    ‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (v : ℂ) * I)‖
      ≤ ∑ m ∈ S, |c m| / Real.sqrt m := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hS m hm
  have hbase : ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) := by push_cast; ring
  have h1 : ‖(c m : ℂ)‖ = |c m| := by simp
  rw [norm_div, norm_mul, hbase, Complex.norm_cpow_eq_rpow_re_of_pos hm0, h1]
  have hre : (((1 / 2 : ℂ) + (v : ℂ) * I)).re = 1 / 2 := by simp
  rw [hre, ← Real.sqrt_eq_rpow]
  have h3 : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hχ m)) h3.le

/-- The window above `Y`: the trivial bound for `G` and the length `T0/2` of the window. -/
private theorem window_pos_le {G : ℝ → ℂ} {T2 Y T0 B : ℝ} (hT2 : 0 < T2) (hY : 0 < Y)
    (hT0 : 0 ≤ T0) (hGc : Continuous G) (hB : ∀ v, ‖G v‖ ≤ B) :
    (∫ v in Y..(Y + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) ≤ B ^ 2 * (T0 / 2) / Y ^ 2 := by
  have hcont : Continuous fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) :=
    (hGc.norm.pow 2).div (by fun_prop) (fun v => by positivity)
  have hpt : ∀ v ∈ Set.Icc Y (Y + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) ≤ B ^ 2 / Y ^ 2 := by
    intro v hv
    have hvY : Y ≤ v := hv.1
    have hv0 : 0 < v := lt_of_lt_of_le hY hvY
    have h1 : ‖G v‖ ^ 2 ≤ B ^ 2 := by
      have h := hB v; nlinarith [norm_nonneg (G v)]
    have h2 : 1 / (T2 ^ 2 + v ^ 2) ≤ 1 / v ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg T2, sq_pos_of_pos hv0]
    have h3 : ‖G v‖ ^ 2 * (1 / (T2 ^ 2 + v ^ 2)) ≤ B ^ 2 * (1 / v ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) = ‖G v‖ ^ 2 * (1 / (T2 ^ 2 + v ^ 2)) := by ring
      _ ≤ B ^ 2 * (1 / v ^ 2) := h3
      _ = B ^ 2 / v ^ 2 := by ring
      _ ≤ B ^ 2 / Y ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
  have hi1 : IntervalIntegrable (fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) volume Y (Y + T0 / 2) :=
    hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun _ : ℝ => B ^ 2 / Y ^ 2) volume Y (Y + T0 / 2) :=
    intervalIntegrable_const
  have hmono : (∫ v in Y..(Y + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))
      ≤ ∫ v in Y..(Y + T0 / 2), B ^ 2 / Y ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) hi1 hi2 hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : (Y + T0 / 2 : ℝ) - Y = T0 / 2 := by ring
  rw [hlen] at hmono
  refine hmono.trans (le_of_eq ?_)
  ring_nf

/-- The window below `-Y`: the same bound, by the change of variable `v ↦ -v`. -/
private theorem window_neg_le {G : ℝ → ℂ} {T2 Y T0 B : ℝ} (hT2 : 0 < T2) (hY : 0 < Y)
    (hT0 : 0 ≤ T0) (hGc : Continuous G) (hB : ∀ v, ‖G v‖ ≤ B) :
    (∫ v in (-(Y + T0 / 2))..(-Y), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) ≤ B ^ 2 * (T0 / 2) / Y ^ 2 := by
  have hcont : Continuous fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) :=
    (hGc.norm.pow 2).div (by fun_prop) (fun v => by positivity)
  rw [← intervalIntegral.integral_comp_neg (a := Y) (b := Y + T0 / 2)
    (f := fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))]
  have hpt : ∀ v ∈ Set.Icc Y (Y + T0 / 2), ‖G (-v)‖ ^ 2 / (T2 ^ 2 + (-v) ^ 2) ≤ B ^ 2 / Y ^ 2 := by
    intro v hv
    have hvY : Y ≤ v := hv.1
    have hv0 : 0 < v := lt_of_lt_of_le hY hvY
    have h1 : ‖G (-v)‖ ^ 2 ≤ B ^ 2 := by
      have h := hB (-v); nlinarith [norm_nonneg (G (-v))]
    have hneg : (-v) ^ 2 = v ^ 2 := neg_sq v
    have h2 : 1 / (T2 ^ 2 + (-v) ^ 2) ≤ 1 / v ^ 2 := by
      rw [hneg, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg T2, sq_pos_of_pos hv0]
    have h3 : ‖G (-v)‖ ^ 2 * (1 / (T2 ^ 2 + (-v) ^ 2)) ≤ B ^ 2 * (1 / v ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖G (-v)‖ ^ 2 / (T2 ^ 2 + (-v) ^ 2) = ‖G (-v)‖ ^ 2 * (1 / (T2 ^ 2 + (-v) ^ 2)) := by ring
      _ ≤ B ^ 2 * (1 / v ^ 2) := h3
      _ = B ^ 2 / v ^ 2 := by ring
      _ ≤ B ^ 2 / Y ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
  have hcont' : Continuous fun v : ℝ => ‖G (-v)‖ ^ 2 / (T2 ^ 2 + (-v) ^ 2) :=
    (hGc.comp continuous_neg).norm.pow 2 |>.div (by fun_prop) (fun v => by positivity)
  have hi1 : IntervalIntegrable (fun v : ℝ => ‖G (-v)‖ ^ 2 / (T2 ^ 2 + (-v) ^ 2))
      volume Y (Y + T0 / 2) := hcont'.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun _ : ℝ => B ^ 2 / Y ^ 2) volume Y (Y + T0 / 2) :=
    intervalIntegrable_const
  have hmono : (∫ v in Y..(Y + T0 / 2), ‖G (-v)‖ ^ 2 / (T2 ^ 2 + (-v) ^ 2))
      ≤ ∫ v in Y..(Y + T0 / 2), B ^ 2 / Y ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) hi1 hi2 hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : (Y + T0 / 2 : ℝ) - Y = T0 / 2 := by ring
  rw [hlen] at hmono
  refine hmono.trans (le_of_eq ?_)
  ring_nf

/-- `sieveQ ε x` is at least a quarter of `Y^(1/16 - 10^-5)`, and that power of `Y` dominates
`exp (0.0687 log x)` for `x ≥ exp 4000`. -/
private theorem sieveQ_sq_ge {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 4000 ≤ x) :
    Real.exp (0.0687 * Real.log x) ≤ 16 * (sieveQ ε x : ℝ) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4000) hx
  set L := Real.log x with hLdef
  have hL : 4000 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hx
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hlogY : Real.log Y = (11 / 20 + ε) * L := by rw [hYdef, hLdef, Real.log_rpow hx0]
  set c : ℝ := 1 / 16 - 1 / 10 ^ 5 with hcdef
  have hcpos : 0 < c := by rw [hcdef]; norm_num
  have hval : (Y ^ (2 * c)) ^ (1 / 2 : ℝ) = Y ^ c := by
    rw [← Real.rpow_mul hY0.le]
    congr 1
    ring
  have hYc4 : 4 ≤ Y ^ c := by
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
      rw [h2]; nlinarith
    have h1 : Real.log 4 ≤ Real.log Y * c := by
      have hA : (11 / 20 : ℝ) ≤ 11 / 20 + ε := by linarith
      have hstep1 : (11 / 20 : ℝ) * 4000 ≤ (11 / 20 + ε) * L :=
        mul_le_mul hA hL (by norm_num) (by linarith)
      have hstep2 : (11 / 20 : ℝ) * 4000 * c ≤ (11 / 20 + ε) * L * c :=
        mul_le_mul_of_nonneg_right hstep1 hcpos.le
      have hnum : (2 : ℝ) ≤ (11 / 20 : ℝ) * 4000 * c := by
        rw [hcdef]; norm_num
      rw [hlogY]
      linarith
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log Y * c) := Real.exp_le_exp.mpr h1
      _ = Y ^ c := (Real.rpow_def_of_pos hY0 c).symm
  have hQge : Y ^ c / 4 ≤ (sieveQ ε x : ℝ) := by
    have hQeq : sieveQ ε x = ⌊(Y ^ (2 * c)) ^ (1 / 2 : ℝ) / 2⌋₊ := rfl
    rw [hQeq, hval]
    have h1 : (⌊Y ^ c / 2⌋₊ : ℝ) ≤ Y ^ c / 2 := Nat.floor_le (by positivity)
    have h2 : Y ^ c / 2 - 1 < (⌊Y ^ c / 2⌋₊ : ℝ) := by
      have h3 := Nat.lt_floor_add_one (Y ^ c / 2)
      linarith
    have h5 : (1 : ℝ) ≤ Y ^ c / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith [h2, h5]
  have hexp : Real.exp (0.0687 * L) ≤ Y ^ (2 * c) := by
    rw [Real.rpow_def_of_pos hY0]
    apply Real.exp_le_exp.mpr
    have hA : (11 / 20 : ℝ) ≤ 11 / 20 + ε := by linarith
    have hstep1 : (11 / 20 : ℝ) * 4000 ≤ (11 / 20 + ε) * L :=
      mul_le_mul hA hL (by norm_num) (by linarith)
    have hstep2 : (11 / 20 : ℝ) * 4000 * (2 * c) ≤ (11 / 20 + ε) * L * (2 * c) :=
      mul_le_mul_of_nonneg_right hstep1 (by linarith)
    have hnum : (0.0687 : ℝ) ≤ (11 / 20 : ℝ) * 4000 * (2 * c) := by
      rw [hcdef]; norm_num
    nlinarith [hstep2, hnum, hL]
  have hY2c : Y ^ (2 * c) = 16 * (Y ^ c / 4) ^ 2 := by
    have h1 : (Y ^ c) ^ 2 = Y ^ (2 * c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      congr 1; ring
    rw [← h1]; ring
  calc Real.exp (0.0687 * L) ≤ Y ^ (2 * c) := hexp
    _ = 16 * (Y ^ c / 4) ^ 2 := hY2c
    _ ≤ 16 * (sieveQ ε x : ℝ) ^ 2 := by
        have h := hQge
        have h0 : (0 : ℝ) ≤ Y ^ c / 4 := by positivity
        nlinarith [h, h0]

/-! ### The elementary numerical facts of the near piece

Each of these is a separate small theorem, so that no single declaration carries the whole
context of the near piece at once. -/

/-- `log x ≥ 4000` on the range of the theorem. -/
private theorem L_ge_4000 {x : ℝ} (hx : Real.exp 4000 ≤ x) : 4000 ≤ Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4000) hx
  rw [Real.le_log_iff_exp_le hx0]
  exact hx

/-- `Y = x^(11/20 + ε) ≥ 1` on the range of the theorem. -/
private theorem Y_ge_one {ε x : ℝ} (hε : 0 ≤ ε) (hx : Real.exp 4000 ≤ x) :
    1 ≤ x ^ (11 / 20 + ε) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4000) hx
  exact Real.one_le_rpow (le_trans (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4000)) hx)
    (by linarith)

/-- `L = log x` and `s = L^(1/3)` satisfy `s^3 = L` and `s ≥ 15`. -/
private theorem s_cube {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    (Real.log x ^ (1 / 3 : ℝ)) ^ 3 = Real.log x ∧ 15 ≤ Real.log x ^ (1 / 3 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4000) hx
  have hL : 4000 ≤ Real.log x := L_ge_4000 hx
  have hL0 : 0 ≤ Real.log x := by linarith
  have hs3 : (Real.log x ^ (1 / 3 : ℝ)) ^ 3 = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hs0 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
  refine ⟨hs3, ?_⟩
  nlinarith [hs3, hs0, hL, mul_nonneg hs0 hs0, mul_nonneg hs0 (mul_nonneg hs0 hs0)]

/-- `T0 = exp (L^(1/3))` is at least `16`. -/
private theorem T0_ge_16 {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    16 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨hs3, hs15⟩ := s_cube hx
  have hlog16 : Real.log 16 ≤ Real.log x ^ (1 / 3 : ℝ) := by
    have h1 : Real.log 16 ≤ 16 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  calc (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr hlog16

/-- `T1 = exp (L^(1/3)/2)` is at most `T0/2`. -/
private theorem T1_le_half_T0 {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2 := by
  obtain ⟨hs3, hs15⟩ := s_cube hx
  set s := Real.log x ^ (1 / 3 : ℝ) with hsdef
  have hexp2 : (2 : ℝ) ≤ Real.exp (s / 2) := by
    have h2 : Real.log 2 ≤ s / 2 := by
      have h3 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (s / 2) := Real.exp_le_exp.mpr h2
  have hsq : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [show (1 / 2 : ℝ) * Real.log x ^ (1 / 3 : ℝ) = s / 2 from by rw [hsdef]; ring, hsq]
  have hp : 0 < Real.exp (s / 2) := Real.exp_pos _
  nlinarith

/-- `T0 = exp (L^(1/3)) ≤ Y`. -/
private theorem T0_le_Y_of_exp {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 4000 ≤ x) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε) :=
  exp_cuberoot_le_Y hε (le_trans (Real.exp_le_exp.mpr (by norm_num)) hx)

/-- `exp 4000` dominates every elementary constant used below. -/
private theorem exp4000_big : (1024000 : ℝ) ≤ Real.exp 4000 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : Real.exp 4000 = (Real.exp 1) ^ 4000 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (2 : ℝ) ^ 21 ≤ (Real.exp 1) ^ 4000 := by
    have h6 : (2 : ℝ) ^ 21 ≤ (Real.exp 1) ^ 21 := pow_le_pow_left₀ (by norm_num) h2 21
    have h7 : (Real.exp 1) ^ 21 ≤ (Real.exp 1) ^ 4000 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ Real.exp 1) (by norm_num : (21 : ℕ) ≤ 4000)
    linarith
  have h5 : (1024000 : ℝ) ≤ 2 ^ 21 := by norm_num
  rw [h3]
  linarith

/-- `L^2` is beaten by `exp (0.05 L)`. -/
private theorem Lsq_le_exp {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    Real.log x ^ 2 ≤ 1600 * Real.exp (0.05 * Real.log x) := by
  have hL : 4000 ≤ Real.log x := L_ge_4000 hx
  have h1 : 1 + 0.025 * Real.log x ≤ Real.exp (0.025 * Real.log x) := by
    have := Real.add_one_le_exp (0.025 * Real.log x); linarith
  have h2 : Real.exp (0.05 * Real.log x)
      = Real.exp (0.025 * Real.log x) * Real.exp (0.025 * Real.log x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : (0 : ℝ) < Real.exp (0.025 * Real.log x) := Real.exp_pos _
  have h4 : (0.025 : ℝ) * Real.log x ≤ Real.exp (0.025 * Real.log x) := by linarith
  rw [h2]
  nlinarith [h4, h3, hL]

/-- `T0 * exp (L^(1/3)/4) ≤ exp (0.01 L)`. -/
private theorem Texp_le {x : ℝ} (hx : Real.exp 4000 ≤ x) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) * Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4)
      ≤ Real.exp (0.01 * Real.log x) := by
  obtain ⟨hs3, hs15⟩ := s_cube hx
  have hs0 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith [L_ge_4000 hx]) _
  have h1 : Real.exp (Real.log x ^ (1 / 3 : ℝ)) * Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4)
      = Real.exp (5 / 4 * Real.log x ^ (1 / 3 : ℝ)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  apply Real.exp_le_exp.mpr
  have hs2 : (100 : ℝ) ≤ (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith [hs15]
  nlinarith [hs3, hs0, hs2]

/-- The numerical comparison that closes the dyadic piece. -/
private theorem fin_bound {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 4000 ≤ x) (q : ℕ) (hq : 1 ≤ q) :
    40 * Real.log x ^ 2 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
        Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4)
      ≤ Real.exp 4000 * (q : ℝ) ^ 2 * (sieveQ ε x : ℝ) ^ 2 := by
  have hTexp := Texp_le hx
  have hLsq := Lsq_le_exp hx
  have hQsq := sieveQ_sq_ge hε hx
  have hKbig := exp4000_big
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ (q : ℝ) from by exact_mod_cast hq]
  have hQnn : (0 : ℝ) ≤ (sieveQ ε x : ℝ) ^ 2 := sq_nonneg _
  have hL0 : (0 : ℝ) ≤ Real.log x := by linarith [L_ge_4000 hx]
  have s1 : 40 * Real.log x ^ 2 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
        Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4)
      = 40 * Real.log x ^ 2 * (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
          Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4)) := by ring
  have s2 : 40 * Real.log x ^ 2 * (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
        Real.exp (Real.log x ^ (1 / 3 : ℝ) / 4))
      ≤ 40 * Real.log x ^ 2 * Real.exp (0.01 * Real.log x) :=
    mul_le_mul_of_nonneg_left hTexp (by positivity)
  have s3 : 40 * Real.log x ^ 2 * Real.exp (0.01 * Real.log x)
      ≤ 40 * (1600 * Real.exp (0.05 * Real.log x)) * Real.exp (0.01 * Real.log x) := by
    have h0 : (0 : ℝ) ≤ Real.exp (0.01 * Real.log x) := (Real.exp_pos _).le
    nlinarith [hLsq, h0]
  have s4 : 40 * (1600 * Real.exp (0.05 * Real.log x)) * Real.exp (0.01 * Real.log x)
      = 64000 * Real.exp (0.06 * Real.log x) := by
    have he : Real.exp (0.05 * Real.log x) * Real.exp (0.01 * Real.log x)
        = Real.exp (0.06 * Real.log x) := by
      rw [← Real.exp_add, show (0.05 : ℝ) * Real.log x + 0.01 * Real.log x
        = 0.06 * Real.log x from by ring]
    calc 40 * (1600 * Real.exp (0.05 * Real.log x)) * Real.exp (0.01 * Real.log x)
        = 64000 * (Real.exp (0.05 * Real.log x) * Real.exp (0.01 * Real.log x)) := by ring
      _ = 64000 * Real.exp (0.06 * Real.log x) := by rw [he]
  have s5 : 64000 * Real.exp (0.06 * Real.log x) ≤ 64000 * Real.exp (0.0687 * Real.log x) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have s6 : 64000 * Real.exp (0.0687 * Real.log x)
      ≤ 64000 * (16 * (sieveQ ε x : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hQsq (by norm_num)
  have s7 : (64000 : ℝ) * (16 * (sieveQ ε x : ℝ) ^ 2) = 1024000 * (sieveQ ε x : ℝ) ^ 2 := by
    ring
  have s8 : (1024000 : ℝ) * (sieveQ ε x : ℝ) ^ 2
      ≤ Real.exp 4000 * (q : ℝ) ^ 2 * (sieveQ ε x : ℝ) ^ 2 := by
    have h9 : (1024000 : ℝ) ≤ Real.exp 4000 * (q : ℝ) ^ 2 := by nlinarith [hKbig, hq1]
    exact mul_le_mul_of_nonneg_right h9 hQnn
  linarith [s1, s2, s3, s4, s5, s6, s7, s8]

set_option maxHeartbeats 4000000 in
private theorem near_dyadic_core {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (x : ℝ) (hx : Real.exp 4000 ≤ x) (q : ℕ) (hq : 1 ≤ q) (hqs : q ≤ sieveQ ε x)
    (c : ℕ → ℝ) (M : ℝ) (hc : ∀ m ∈ rightInterval ε x, |c m| ≤ M)
    (i : ℕ) (hi : i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊) :
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m -
            cutWeight (1 / (x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q),
          x ^ (11 / 20 + ε) / (q * sieveQ ε x), Real.exp (Real.log x ^ (1 / 3 : ℝ)),
          x ^ (11 / 20 + ε)] ≤
        Real.exp 4000 * Real.log x ^ (2 : ℝ) *
          (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] +
           Real.sqrt (I52[rightInterval ε x,
              fun m : ℕ => (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q),
              x ^ (11 / 20 + ε) / (q * sieveQ ε x),
              Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)), x ^ (11 / 20 + ε)] *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        Real.exp 4000 * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  -- ## basic facts, cited from the separate numerical lemmas
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4000) hx
  set L := Real.log x with hLdef
  have hL : 4000 ≤ L := L_ge_4000 hx
  have hL0 : 0 < L := by linarith
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY1 : 1 ≤ Y := Y_ge_one hε.le hx
  have hY0 : 0 < Y := by linarith
  have hlogY : Real.log Y = (11 / 20 + ε) * L := by
    rw [hYdef, hLdef, Real.log_rpow hx0]
  have hQsq : Real.exp (0.0687 * L) ≤ 16 * (sieveQ ε x : ℝ) ^ 2 := by
    have h := sieveQ_sq_ge hε hx
    simpa only [hLdef] using h
  have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by
    have h1 : (0 : ℝ) < Real.exp (0.0687 * L) := Real.exp_pos _
    have h2 : (0 : ℝ) < 16 * (sieveQ ε x : ℝ) ^ 2 := lt_of_lt_of_le h1 hQsq
    nlinarith [sq_nonneg (sieveQ ε x : ℝ)]
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set T2 := Y / ((q : ℝ) * (sieveQ ε x : ℝ)) with hT2def
  have hQcast : ((q * sieveQ ε x : ℕ) : ℝ) = (q : ℝ) * (sieveQ ε x : ℝ) := by
    push_cast; ring
  have hT2pos : 0 < T2 := by
    rw [hT2def]
    have h1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    exact div_pos hY0 (by positivity)
  set s := L ^ (1 / 3 : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0.le _
  have hs3 : s ^ 3 = L := by
    have h := (s_cube hx).1
    simpa only [hLdef, hsdef] using h
  have hs15 : 15 ≤ s := by
    have h := (s_cube hx).2
    simpa only [hLdef, hsdef] using h
  set T0 := Real.exp s with hT0def
  have hT016 : 16 ≤ T0 := by
    have h := T0_ge_16 hx
    simpa only [hT0def, hsdef, hLdef] using h
  have hT0pos : 0 < T0 := by linarith
  have hT0Y : T0 ≤ Y := by
    have h := T0_le_Y_of_exp hε hx
    simpa only [hT0def, hsdef, hLdef, hYdef] using h
  have hsL : s ≤ L := by
    have h2 : (1 : ℝ) ≤ s ^ 2 := by nlinarith [hs15]
    nlinarith [hs3, hs0, h2, mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ s ^ 2 - 1)]
  set T1 := Real.exp (1 / 2 * s) with hT1def
  have hT1pos : 0 < T1 := Real.exp_pos _
  have hT0T1 : T1 ≤ T0 / 2 := by
    have h := T1_le_half_T0 hx
    simpa only [hT1def, hT0def, hsdef, hLdef] using h
  have hT1Y : T1 ≤ Y := hT0T1.trans (by linarith)
  have hfin : 40 * L ^ 2 * T0 * Real.exp (s / 4) ≤
      Real.exp 4000 * (q : ℝ) ^ 2 * (sieveQ ε x : ℝ) ^ 2 := by
    have h := fin_bound hε hx q hq
    simpa only [hLdef, hT0def, hsdef] using h
  -- ## the polynomial, its continuity and its trivial bound
  set S := rightInterval ε x with hSdef
  set χ : ℕ → ℂ := fun m => (1 : DirichletCharacter ℂ q) (m : ZMod q) with hχdef
  have hχ1 : ∀ m, ‖χ m‖ ≤ 1 := fun m => DirichletCharacter.norm_le_one _ _
  have hSpos : ∀ m ∈ S, 0 < m := by
    intro m hm
    have hm' : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := hm
    have h : ⌊Y⌋₊ < m := (Finset.mem_Ioc.mp hm').1
    have h2 : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show ⌊Y⌋₊ + 1 ≤ m from h)
    have h3 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    have h4 : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast h4
  have hSne : S.Nonempty := by
    have hle : ⌊Y⌋₊ + 1 ≤ ⌊2 * Y⌋₊ := by
      have h2 : ((⌊Y⌋₊ : ℝ) + 1) ≤ 2 * Y := by
        have h3 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
        linarith
      have h1 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Y := by
        have h4 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) = (⌊Y⌋₊ : ℝ) + 1 := by push_cast; ring
        rw [h4]; exact h2
      exact Nat.le_floor h1
    exact ⟨⌊Y⌋₊ + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, hle⟩⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨m, hm⟩ := hSne
    exact (abs_nonneg (c m)).trans (hc m (by rwa [hSdef] at hm ⊢))
  set G : ℝ → ℂ := fun v => ∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (v : ℂ) * I) with hGdef
  have hGc : Continuous G := dirichletPoly_continuous S hSpos c χ
  set B : ℝ := 2 * M * Real.sqrt Y with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hBbound : ∀ v, ‖G v‖ ≤ B := by
    intro v
    rw [hBdef, hGdef]
    refine (dirichletPoly_norm_le S hSpos c χ hχ1 v).trans ?_
    have h1 : ∀ m ∈ S, |c m| / Real.sqrt (m : ℝ) ≤ M / Real.sqrt (m : ℝ) := by
      intro m hm
      exact div_le_div_of_nonneg_right (hc m (hSdef ▸ hm)) (Real.sqrt_nonneg _)
    calc ∑ m ∈ S, |c m| / Real.sqrt (m : ℝ) ≤ ∑ m ∈ S, M / Real.sqrt (m : ℝ) :=
          Finset.sum_le_sum h1
      _ = M * ∑ m ∈ S, 1 / Real.sqrt (m : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm; ring
      _ ≤ M * (2 * Real.sqrt Y) := by
          apply mul_le_mul_of_nonneg_left _ hM0
          rw [hSdef]
          exact sum_inv_sqrt_le hY1
      _ = 2 * M * Real.sqrt Y := by ring
  -- ## the shift range and the pointwise Cauchy step
  have hU1 : 0 < 1 / Y ^ 3 := by positivity
  have hU2 : 1 / Y ^ 3 ≤ T0 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ Y ^ 3 := by
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ Y * Y * Y := by
            apply mul_le_mul (mul_le_mul hY1 hY1 (by norm_num) (by linarith)) hY1
              (by norm_num) (by positivity)
        _ = Y ^ 3 := by ring
    nlinarith [hT016, h1]
  set Hfun : ℝ → ℂ := fun t => ∑ m ∈ S,
    (((c m * (cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m - cutWeight (1 / Y ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * χ m)
      / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hHdef
  set Cpt : ℝ := (1 / (2 * Real.pi ^ 2)) * (3 * L) with hCptdef
  have hCpt0 : 0 ≤ Cpt := by rw [hCptdef]; positivity
  have hpt : ∀ t : ℝ, ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)
      ≤ Cpt * ((1 / (T2 ^ 2 + t ^ 2)) *
          ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) := by
    intro t
    have hN : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
    have h := cut_block_norm_sq_le (U1 := 1 / Y ^ 3) (U2 := T0 / 2) (N := (i : ℝ) + 1 / 2)
      hU1 hU2 hN S hSpos c χ t
    have hInt0 : 0 ≤ ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u := by
      apply intervalIntegral.integral_nonneg hU2
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hU1 hu.1
      positivity
    have hlog : Real.log ((T0 / 2) / (1 / Y ^ 3)) ≤ 3 * L := by
      have hmul : (T0 / 2) / (1 / Y ^ 3) = (T0 / 2) * Y ^ 3 := by field_simp
      rw [hmul, Real.log_mul (by positivity) (by positivity)]
      have h2 : Real.log (T0 / 2) ≤ L := by
        have h3 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have h4 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        rw [Real.log_div (by positivity) (by norm_num), hT0def, Real.log_exp]
        linarith
      have h3 : Real.log (Y ^ 3) = 3 * Real.log Y := by rw [Real.log_pow]; push_cast; ring
      have h4 : Real.log Y ≤ (3 / 5) * L := by
        rw [hlogY]; nlinarith [hε, hL]
      rw [h3]
      linarith
    have hkey : ‖Hfun t‖ ^ 2 ≤ (1 / (2 * Real.pi ^ 2)) * (Real.log ((T0 / 2) / (1 / Y ^ 3)) *
        ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) := by
      rw [hHdef]
      exact h
    have hstep : (1 / (2 * Real.pi ^ 2)) * (Real.log ((T0 / 2) / (1 / Y ^ 3)) *
        ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u)
        ≤ Cpt * ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u := by
      have hstep2 : Real.log ((T0 / 2) / (1 / Y ^ 3)) *
          ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u
          ≤ (3 * L) * ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u :=
        mul_le_mul_of_nonneg_right hlog hInt0
      calc (1 / (2 * Real.pi ^ 2)) * (Real.log ((T0 / 2) / (1 / Y ^ 3)) *
            ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u)
          ≤ (1 / (2 * Real.pi ^ 2)) * ((3 * L) *
              ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ = Cpt * ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u := by
            rw [hCptdef]; ring
    have hw : (0 : ℝ) < 1 / (T2 ^ 2 + t ^ 2) := by positivity
    calc ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)
        = (1 / (T2 ^ 2 + t ^ 2)) * ‖Hfun t‖ ^ 2 := by ring
      _ ≤ (1 / (T2 ^ 2 + t ^ 2)) * (Cpt * ∫ u in (1 / Y ^ 3)..(T0 / 2),
            (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) := by
          apply mul_le_mul_of_nonneg_left _ hw.le
          exact hkey.trans hstep
      _ = Cpt * ((1 / (T2 ^ 2 + t ^ 2)) * ∫ u in (1 / Y ^ 3)..(T0 / 2),
            (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) := by ring
  -- ## the log factor of the shift range
  have hlogU : Real.log ((T0 / 2) / (1 / Y ^ 3)) ≤ 3 * L := by
    have hmul : (T0 / 2) / (1 / Y ^ 3) = (T0 / 2) * Y ^ 3 := by field_simp
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
    have h2 : Real.log (T0 / 2) ≤ L := by
      rw [Real.log_div (by positivity) (by norm_num), hT0def, Real.log_exp]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h4 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have h3 : Real.log (Y ^ 3) = 3 * Real.log Y := by rw [Real.log_pow]; push_cast; ring
    rw [h3, hlogY]
    nlinarith [hε, hε8, hL]
  -- ## continuity in `t` of the shift integral
  have hKcont : Continuous fun t : ℝ => (1 / (T2 ^ 2 + t ^ 2)) *
      ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u := by
    have heq : ∀ t : ℝ, (1 / (T2 ^ 2 + t ^ 2)) *
        ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u
        = ∫ u in (1 / Y ^ 3)..(T0 / 2),
            (1 / (T2 ^ 2 + t ^ 2)) * ((‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / max u (1 / Y ^ 3)) := by
      intro t
      rw [intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hU2] at hu
      simp only
      rw [max_eq_left hu.1]
    simp only [heq]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    have hden : Continuous fun p : ℝ × ℝ => max p.2 (1 / Y ^ 3) :=
      continuous_snd.max continuous_const
    have hden0 : ∀ p : ℝ × ℝ, max p.2 (1 / Y ^ 3) ≠ 0 := fun p =>
      ne_of_gt (lt_of_lt_of_le hU1 (le_max_right _ _))
    have h1 : Continuous fun p : ℝ × ℝ => (1 / (T2 ^ 2 + p.1 ^ 2)) :=
      continuous_const.div (by fun_prop) (fun p => by positivity)
    have h2 : Continuous fun p : ℝ × ℝ => ‖G (p.1 + p.2)‖ ^ 2 + ‖G (p.1 - p.2)‖ ^ 2 :=
      (((hGc.comp (continuous_fst.add continuous_snd)).norm).pow 2).add
        (((hGc.comp (continuous_fst.sub continuous_snd)).norm).pow 2)
    exact h1.mul (h2.div hden hden0)
  have hHcont : Continuous fun t : ℝ => ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2) := by
    have hHc : Continuous Hfun := by
      rw [hHdef]
      refine continuous_finsetSum _ fun m hm => ?_
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hSpos m hm).ne'
      refine Continuous.div continuous_const
        (Continuous.const_cpow (by fun_prop) (Or.inl hm0)) fun u => ?_
      rw [Complex.cpow_def_of_ne_zero hm0]
      exact Complex.exp_ne_zero _
    exact (hHc.norm.pow 2).div (by fun_prop) (fun t => by positivity)
  -- ## the two halves
  have hfWc : Continuous fun v : ℝ => ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) :=
    (hGc.norm.pow 2).div (by fun_prop) (fun v => by positivity)
  set Fpos : ℝ := ∫ v in T1..Y, ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hFposdef
  set Fneg : ℝ := ∫ v in (-Y)..(-T1), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hFnegdef
  set Wpos : ℝ := ∫ v in Y..(Y + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hWposdef
  set Wneg : ℝ := ∫ v in (-(Y + T0 / 2))..(-Y), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hWnegdef
  have hbigpos : ∀ t ∈ Set.uIcc T0 Y, T0 ≤ |t| := by
    intro t ht
    rw [Set.uIcc_of_le hT0Y] at ht
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact ht.1
  have hbigneg : ∀ t ∈ Set.uIcc (-Y) (-T0), T0 ≤ |t| := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -Y ≤ -T0)] at ht
    rw [abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]
  have hP := shifted_integral_le (G := G) (T2 := T2) (T0 := T0) (U1 := 1 / Y ^ 3)
    (a := T0) (b := Y) (B := B) hT2pos (by linarith : 2 ≤ T0) hU1 hU2 hT0Y hbigpos hGc hBbound hB0
  have hN := shifted_integral_le (G := G) (T2 := T2) (T0 := T0) (U1 := 1 / Y ^ 3)
    (a := -Y) (b := -T0) (B := B) hT2pos (by linarith : 2 ≤ T0) hU1 hU2 (by linarith) hbigneg hGc hBbound hB0
  have hPoshalf : (∫ t in T0..Y, ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤
      Cpt * ∫ t in T0..Y, (1 / (T2 ^ 2 + t ^ 2)) *
        ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT0Y _ _ (fun t ht => hpt t)
    · exact hHcont.intervalIntegrable _ _
    · exact (continuous_const.mul hKcont).intervalIntegrable _ _
  have hNegHalf : (∫ t in (-Y)..(-T0), ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤
      Cpt * ∫ t in (-Y)..(-T0), (1 / (T2 ^ 2 + t ^ 2)) *
        ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) _ _ (fun t ht => hpt t)
    · exact hHcont.intervalIntegrable _ _
    · exact (continuous_const.mul hKcont).intervalIntegrable _ _
  set I1p : ℝ := ∫ v in (T0 + 1 / Y ^ 3)..(Y + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hI1pdef
  set I2p : ℝ := ∫ v in (T0 - T0 / 2)..(Y - 1 / Y ^ 3), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hI2pdef
  set I1n : ℝ := ∫ v in (-Y + 1 / Y ^ 3)..(-T0 + T0 / 2), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hI1ndef
  set I2n : ℝ := ∫ v in (-Y - T0 / 2)..(-T0 - 1 / Y ^ 3), ‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2) with hI2ndef
  have hnn : ∀ a b : ℝ, a ≤ b → (0 : ℝ) ≤ ∫ v in a..b, (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) := by
    intro a b hab
    apply intervalIntegral.integral_nonneg hab
    intro v hv
    positivity
  have hP' := hP
  have hN' := hN
  have hI1p : I1p ≤ Fpos + Wpos := by
    have h1 : I1p ≤ ∫ v in T1..(Y + T0 / 2), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) := by
      rw [hI1pdef]
      apply intervalIntegral.integral_mono_interval (c := T1) (d := Y + T0 / 2)
      · linarith
      · linarith
      · exact le_rfl
      · filter_upwards with v
        positivity
      · exact hfWc.intervalIntegrable _ _
    have h2 : (∫ v in T1..(Y + T0 / 2), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)))
        = (∫ v in T1..Y, (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))) + (∫ v in Y..(Y + T0 / 2), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))) :=
      (intervalIntegral.integral_add_adjacent_intervals (hfWc.intervalIntegrable _ _)
        (hfWc.intervalIntegrable _ _)).symm
    rw [h2] at h1
    rw [hFposdef, hWposdef]
    exact h1
  have hI2p : I2p ≤ Fpos := by
    have h1 : I2p ≤ ∫ v in T1..Y, (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) := by
      rw [hI2pdef]
      apply intervalIntegral.integral_mono_interval (c := T1) (d := Y)
      · linarith
      · linarith
      · linarith
      · filter_upwards with v
        positivity
      · exact hfWc.intervalIntegrable _ _
    rw [hFposdef]
    exact h1
  have hI1n : I1n ≤ Fneg := by
    have h1 : I1n ≤ ∫ v in (-Y)..(-T1), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) := by
      rw [hI1ndef]
      apply intervalIntegral.integral_mono_interval (c := -Y) (d := -T1)
      · linarith
      · linarith
      · linarith
      · filter_upwards with v
        positivity
      · exact hfWc.intervalIntegrable _ _
    rw [hFnegdef]
    exact h1
  have hI2n : I2n ≤ Fneg + Wneg := by
    have h1 : I2n ≤ ∫ v in (-(Y + T0 / 2))..(-T1), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)) := by
      rw [hI2ndef]
      apply intervalIntegral.integral_mono_interval (c := -(Y + T0 / 2)) (d := -T1)
      · linarith
      · linarith
      · linarith
      · filter_upwards with v
        positivity
      · exact hfWc.intervalIntegrable _ _
    have h2 : (∫ v in (-(Y + T0 / 2))..(-T1), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2)))
        = (∫ v in (-(Y + T0 / 2))..(-Y), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))) + (∫ v in (-Y)..(-T1), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))) :=
      (intervalIntegral.integral_add_adjacent_intervals (hfWc.intervalIntegrable _ _)
        (hfWc.intervalIntegrable _ _)).symm
    rw [h2] at h1
    rw [hFnegdef, hWnegdef]
    linarith [h1]
  have hWpos : Wpos ≤ 2 * M ^ 2 * T0 / Y := by
    have h1 : Wpos ≤ B ^ 2 * (T0 / 2) / Y ^ 2 := by
      rw [hWposdef]
      exact window_pos_le hT2pos hY0 (by linarith) hGc hBbound
    have h2 : B ^ 2 = 4 * M ^ 2 * Y := by
      rw [hBdef]
      have hs : Real.sqrt Y * Real.sqrt Y = Y := by
        rw [← pow_two]; exact Real.sq_sqrt hY0.le
      nlinarith [hs]
    rw [h2] at h1
    have h3 : 4 * M ^ 2 * Y * (T0 / 2) / Y ^ 2 = 2 * M ^ 2 * T0 / Y := by
      field_simp
      ring
    linarith [h3]
  have hWneg : Wneg ≤ 2 * M ^ 2 * T0 / Y := by
    have h1 : Wneg ≤ B ^ 2 * (T0 / 2) / Y ^ 2 := by
      rw [hWnegdef]
      exact window_neg_le hT2pos hY0 (by linarith) hGc hBbound
    have h2 : B ^ 2 = 4 * M ^ 2 * Y := by
      rw [hBdef]
      have hs : Real.sqrt Y * Real.sqrt Y = Y := by
        rw [← pow_two]; exact Real.sq_sqrt hY0.le
      nlinarith [hs]
    rw [h2] at h1
    have h3 : 4 * M ^ 2 * Y * (T0 / 2) / Y ^ 2 = 2 * M ^ 2 * T0 / Y := by
      field_simp
      ring
    linarith [h3]
  have hPbound : (∫ t in T0..Y, ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤
      Cpt * (3 * L) * ((9 / 4) * (I1p + I2p)) := by
    have h1 : Cpt * (∫ t in T0..Y, (1 / (T2 ^ 2 + t ^ 2)) *
        ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) ≤
        Cpt * (Real.log ((T0 / 2) / (1 / Y ^ 3)) * ((9 / 4) * (I1p + I2p))) :=
      mul_le_mul_of_nonneg_left hP' hCpt0
    refine hPoshalf.trans (h1.trans ?_)
    have hnn2 : (0 : ℝ) ≤ (9 / 4) * (I1p + I2p) := by
      have h2 := hnn (T0 + 1 / Y ^ 3) (Y + T0 / 2) (by linarith)
      have h3 := hnn (T0 - T0 / 2) (Y - 1 / Y ^ 3) (by linarith)
      linarith
    have hstep : Real.log ((T0 / 2) / (1 / Y ^ 3)) * ((9 / 4) * (I1p + I2p))
        ≤ (3 * L) * ((9 / 4) * (I1p + I2p)) :=
      mul_le_mul_of_nonneg_right hlogU hnn2
    calc Cpt * (Real.log ((T0 / 2) / (1 / Y ^ 3)) * ((9 / 4) * (I1p + I2p)))
        ≤ Cpt * ((3 * L) * ((9 / 4) * (I1p + I2p))) := mul_le_mul_of_nonneg_left hstep hCpt0
      _ = Cpt * (3 * L) * ((9 / 4) * (I1p + I2p)) := by ring
  have hNbound : (∫ t in (-Y)..(-T0), ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤
      Cpt * (3 * L) * ((9 / 4) * (I1n + I2n)) := by
    have h1 : Cpt * (∫ t in (-Y)..(-T0), (1 / (T2 ^ 2 + t ^ 2)) *
        ∫ u in (1 / Y ^ 3)..(T0 / 2), (‖G (t + u)‖ ^ 2 + ‖G (t - u)‖ ^ 2) / u) ≤
        Cpt * (Real.log ((T0 / 2) / (1 / Y ^ 3)) * ((9 / 4) * (I1n + I2n))) :=
      mul_le_mul_of_nonneg_left hN' hCpt0
    refine hNegHalf.trans (h1.trans ?_)
    have hnn2 : (0 : ℝ) ≤ (9 / 4) * (I1n + I2n) := by
      have h2 := hnn (-Y + 1 / Y ^ 3) (-T0 + T0 / 2) (by linarith)
      have h3 := hnn (-Y - T0 / 2) (-T0 - 1 / Y ^ 3) (by linarith)
      linarith
    have hstep : Real.log ((T0 / 2) / (1 / Y ^ 3)) * ((9 / 4) * (I1n + I2n))
        ≤ (3 * L) * ((9 / 4) * (I1n + I2n)) :=
      mul_le_mul_of_nonneg_right hlogU hnn2
    calc Cpt * (Real.log ((T0 / 2) / (1 / Y ^ 3)) * ((9 / 4) * (I1n + I2n)))
        ≤ Cpt * ((3 * L) * ((9 / 4) * (I1n + I2n))) := mul_le_mul_of_nonneg_left hstep hCpt0
      _ = Cpt * (3 * L) * ((9 / 4) * (I1n + I2n)) := by ring
  have hconst : Cpt * (3 * L) * (9 / 4) ≤ 5 * L ^ 2 := by
    have heq : Cpt * (3 * L) * (9 / 4) = (81 / (8 * Real.pi ^ 2)) * L ^ 2 := by
      rw [hCptdef]; field_simp; ring
    rw [heq]
    have h1 : (81 / (8 * Real.pi ^ 2) : ℝ) ≤ 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hWtot : Wpos + Wneg ≤ 4 * M ^ 2 * T0 / Y := by
    have h2 : (2 : ℝ) * (2 * M ^ 2 * T0 / Y) = 4 * M ^ 2 * T0 / Y := by ring
    linarith [hWpos, hWneg, h2]
  have hF0 : 0 ≤ Fpos + Fneg := by
    have h2 := hnn T1 Y (by linarith)
    have h3 := hnn (-Y) (-T1) (by linarith)
    linarith
  have hX0 : (0 : ℝ) ≤ 2 * (Fpos + Fneg) + (Wpos + Wneg) := by
    have h5 := hnn Y (Y + T0 / 2) (by linarith)
    have h6 := hnn (-(Y + T0 / 2)) (-Y) (by linarith)
    linarith
  have hLHS : (∫ t in (-Y)..(-T0), ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2))
      + (∫ t in T0..Y, ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤
      10 * L ^ 2 * (Fpos + Fneg) + 20 * L ^ 2 * M ^ 2 * T0 / Y := by
    have hsum : (9 / 4) * (I1p + I2p) + (9 / 4) * (I1n + I2n)
        ≤ (9 / 4) * (2 * (Fpos + Fneg) + (Wpos + Wneg)) := by
      linarith [hI1p, hI2p, hI1n, hI2n]
    have hstep1 : (∫ t in T0..Y, ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2))
        + (∫ t in (-Y)..(-T0), ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤
        Cpt * (3 * L) * ((9 / 4) * (I1p + I2p)) + Cpt * (3 * L) * ((9 / 4) * (I1n + I2n)) :=
      add_le_add hPbound hNbound
    have hstep2 : Cpt * (3 * L) * ((9 / 4) * (I1p + I2p)) + Cpt * (3 * L) * ((9 / 4) * (I1n + I2n))
        = Cpt * (3 * L) * ((9 / 4) * (I1p + I2p) + (9 / 4) * (I1n + I2n)) := by ring
    have hstep3 : Cpt * (3 * L) * ((9 / 4) * (I1p + I2p) + (9 / 4) * (I1n + I2n))
        ≤ Cpt * (3 * L) * ((9 / 4) * (2 * (Fpos + Fneg) + (Wpos + Wneg))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hstep4 : Cpt * (3 * L) * ((9 / 4) * (2 * (Fpos + Fneg) + (Wpos + Wneg)))
        = (Cpt * (3 * L) * (9 / 4)) * (2 * (Fpos + Fneg) + (Wpos + Wneg)) := by ring
    have hstep5 : (Cpt * (3 * L) * (9 / 4)) * (2 * (Fpos + Fneg) + (Wpos + Wneg))
        ≤ (5 * L ^ 2) * (2 * (Fpos + Fneg) + (Wpos + Wneg)) :=
      mul_le_mul_of_nonneg_right hconst hX0
    have hstep6 : (5 * L ^ 2) * (2 * (Fpos + Fneg) + (Wpos + Wneg))
        ≤ 10 * L ^ 2 * (Fpos + Fneg) + 20 * L ^ 2 * M ^ 2 * T0 / Y := by
      have hL2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
      have h16 : L ^ 2 * (Wpos + Wneg) ≤ L ^ 2 * (4 * M ^ 2 * T0 / Y) :=
        mul_le_mul_of_nonneg_left hWtot hL2
      have h5 : 5 * (L ^ 2 * (Wpos + Wneg)) ≤ 5 * (L ^ 2 * (4 * M ^ 2 * T0 / Y)) :=
        mul_le_mul_of_nonneg_left h16 (by norm_num)
      have e1 : (5 * L ^ 2) * (2 * (Fpos + Fneg) + (Wpos + Wneg))
          = 10 * (L ^ 2 * (Fpos + Fneg)) + 5 * (L ^ 2 * (Wpos + Wneg)) := by ring
      have e2 : 10 * L ^ 2 * (Fpos + Fneg) + 20 * L ^ 2 * M ^ 2 * T0 / Y
          = 10 * (L ^ 2 * (Fpos + Fneg)) + 5 * (L ^ 2 * (4 * M ^ 2 * T0 / Y)) := by ring
      rw [e1, e2]
      linarith [h5]
    linarith [hstep1, hstep2, hstep3, hstep4, hstep5, hstep6]
  have hDform : Y / T2 ^ 2 = (q : ℝ) ^ 2 * (sieveQ ε x : ℝ) ^ 2 / Y := by
    rw [hT2def]
    field_simp
  have hexps : Real.exp (s / 4) * Real.exp (-(1 / 4) * s) = 1 := by
    rw [← Real.exp_add]
    have h1 : s / 4 + -(1 / 4) * s = 0 := by ring
    rw [h1, Real.exp_zero]
  have hfinal : 40 * L ^ 2 * M ^ 2 * T0 / Y ≤
      Real.exp 4000 * (M ^ 2 * (Y / T2 ^ 2)) * Real.exp (-(1 / 4) * s) := by
    have hcoef : (0 : ℝ) ≤ M ^ 2 / Y * Real.exp (-(1 / 4) * s) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hfin hcoef
    rw [hDform]
    calc 40 * L ^ 2 * M ^ 2 * T0 / Y
        = (40 * L ^ 2 * T0 * (M ^ 2 / Y)) * (Real.exp (s / 4) * Real.exp (-(1 / 4) * s)) := by
          rw [hexps]; ring
      _ = 40 * L ^ 2 * T0 * Real.exp (s / 4) * (M ^ 2 / Y * Real.exp (-(1 / 4) * s)) := by ring
      _ ≤ Real.exp 4000 * (q : ℝ) ^ 2 * (sieveQ ε x : ℝ) ^ 2 *
            (M ^ 2 / Y * Real.exp (-(1 / 4) * s)) := h1
      _ = Real.exp 4000 * (M ^ 2 * ((q : ℝ) ^ 2 * (sieveQ ε x : ℝ) ^ 2 / Y)) *
            Real.exp (-(1 / 4) * s) := by ring
  have hI52split : I52[S, fun m =>
      (((c m * (cutWeight (T0 / 2) ((i : ℝ) + 1 / 2) m - cutWeight (1 / Y ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * χ m),
      T2, T0, Y] = (∫ t in (-Y)..(-T0), ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2))
        + (∫ t in T0..Y, ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2)) := rfl
  have hFsplit : I52[S, fun m => (c m : ℂ) * χ m, T2, T1, Y]
      = (∫ v in (-Y)..(-T1), (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))) + (∫ v in T1..Y, (‖G v‖ ^ 2 / (T2 ^ 2 + v ^ 2))) := rfl
  rw [hI52split, hFsplit, ← hFnegdef, ← hFposdef]
  have hsqrt : (0 : ℝ) ≤ Real.exp 4000 * L ^ 2 *
      Real.sqrt ((Fneg + Fpos) * (M ^ 2 * (Y / T2 ^ 2))) := by positivity
  have h10 : 10 * L ^ 2 * (Fneg + Fpos) ≤ Real.exp 4000 * L ^ 2 * (Fneg + Fpos) := by
    have hK : (10 : ℝ) ≤ Real.exp 4000 := by
      have h1 : (4000 : ℝ) + 1 ≤ Real.exp 4000 := Real.add_one_le_exp 4000
      linarith
    have h1 : (0 : ℝ) ≤ Fneg + Fpos := by linarith [hF0]
    have h0 : (0 : ℝ) ≤ L ^ 2 * (Fneg + Fpos) := by positivity
    calc 10 * L ^ 2 * (Fneg + Fpos) = 10 * (L ^ 2 * (Fneg + Fpos)) := by ring
      _ ≤ Real.exp 4000 * (L ^ 2 * (Fneg + Fpos)) := mul_le_mul_of_nonneg_right hK h0
      _ = Real.exp 4000 * L ^ 2 * (Fneg + Fpos) := by ring
  have hposY : (0 : ℝ) ≤ L ^ 2 * M ^ 2 * T0 / Y := by positivity
  have h20 : 20 * L ^ 2 * M ^ 2 * T0 / Y
      ≤ Real.exp 4000 * (M ^ 2 * (Y / T2 ^ 2)) * Real.exp (-(1 / 4) * s) := by
    have h2 : 20 * L ^ 2 * M ^ 2 * T0 / Y = 20 * (L ^ 2 * M ^ 2 * T0 / Y) := by ring
    have h4 : 40 * L ^ 2 * M ^ 2 * T0 / Y = 40 * (L ^ 2 * M ^ 2 * T0 / Y) := by ring
    rw [h4] at hfinal
    rw [h2]
    linarith [hfinal, hposY]
  rw [Real.rpow_two]
  have hA := hLHS
  have h1 : (∫ t in (-Y)..(-T0), ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2))
      + (∫ t in T0..Y, ‖Hfun t‖ ^ 2 / (T2 ^ 2 + t ^ 2))
      ≤ 10 * (L ^ 2 * (Fneg + Fpos)) + 20 * (L ^ 2 * M ^ 2 * T0 / Y) := by
    have e1 : 10 * L ^ 2 * (Fpos + Fneg) + 20 * L ^ 2 * M ^ 2 * T0 / Y
        = 10 * (L ^ 2 * (Fneg + Fpos)) + 20 * (L ^ 2 * M ^ 2 * T0 / Y) := by ring
    linarith [hA, e1]
  have hR : Real.exp 4000 * L ^ 2 *
        ((Fneg + Fpos) + Real.sqrt ((Fneg + Fpos) * (M ^ 2 * (Y / T2 ^ 2))))
      + Real.exp 4000 * (M ^ 2 * (Y / T2 ^ 2)) * Real.exp (-(1 / 4) * s)
      = (Real.exp 4000 * L ^ 2 * (Fneg + Fpos)
        + Real.exp 4000 * L ^ 2 * Real.sqrt ((Fneg + Fpos) * (M ^ 2 * (Y / T2 ^ 2))))
      + Real.exp 4000 * (M ^ 2 * (Y / T2 ^ 2)) * Real.exp (-(1 / 4) * s) := by ring
  have hB1 : 10 * (L ^ 2 * (Fneg + Fpos)) ≤ Real.exp 4000 * (L ^ 2 * (Fneg + Fpos)) := by
    have hK : (10 : ℝ) ≤ Real.exp 4000 := by
      have h1 : (4000 : ℝ) + 1 ≤ Real.exp 4000 := Real.add_one_le_exp 4000
      linarith
    have h1 : (0 : ℝ) ≤ Fneg + Fpos := by linarith [hF0]
    have h0 : (0 : ℝ) ≤ L ^ 2 * (Fneg + Fpos) := by positivity
    exact mul_le_mul_of_nonneg_right hK h0
  have hB3 : (0 : ℝ) ≤ Real.exp 4000 * L ^ 2 *
      Real.sqrt ((Fneg + Fpos) * (M ^ 2 * (Y / T2 ^ 2))) := by positivity
  rw [hR]
  linarith [h1, hB1, h20, hB3]

/-- LEAF: the dyadic shifts of the near piece of the truncation under display 5.2 of P0069
page 43. Class MEDIUM. Shifts `Y^(-3) ≤ u ≤ T0/2`: the polynomial is
`(1/(2πi)) ∫ (N^(iu) G(t+u) - N^(-iu) G(t-u)) du/u` over that range, no singularity.
Cauchy's inequality for `du/u`, of mass at most `4 L`; the shifted height v has
`|t|/2 ≤ |v| ≤ 3|t|/2`, weights agree within 9/4, `|v| ≤ Y` gives `C L^2 F`, the window
`Y < |v| ≤ Y + T0/2` gives `C L^2 M^2 D (T2/Y)^2` by Montgomery Vaughan, Multiplicative
Number Theory I, Section 7.1 Corollary 3. Hand check in
notes/fable-20261129/BHP1997-m1-cutnear.md. -/
theorem leaf_cut_near_dyadic {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      I52[rightInterval ε x,
          fun m : ℕ => ((c m * (cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m -
            cutWeight (1 / (x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) *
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
  refine ⟨Real.exp 4000, 2, by positivity, by norm_num, ?_⟩
  intro x hx q hq hqs c M hc i hi
  exact near_dyadic_core hε hε8 x hx q hq hqs c M hc i hi

/-- The near piece of the truncation under display 5.2 of P0069 page 43, from its tiny and
dyadic shifts. CONDITIONAL ON the LEAF `leaf_cut_near_dyadic`; the tiny shifts `cut_near_tiny` are PROVED. -/
theorem leaf_cut_main_near_closed {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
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
  obtain ⟨K1, k1, hK1, hk1, htiny⟩ := cut_near_tiny hε hε8
  obtain ⟨K2, k2, hK2, hk2, hdy⟩ := leaf_cut_near_dyadic hε hε8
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
    (fun m : ℕ => ((c m * cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun _ : ℕ => (0 : ℂ))
    (fun m : ℕ => ((c m * cutWeight (1 / (x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (fun m : ℕ => ((c m * (cutWeight (Real.exp (Real.log x ^ (1 / 3 : ℝ)) / 2) ((i : ℝ) + 1 / 2) m -
            cutWeight (1 / (x ^ (11 / 20 + ε)) ^ 3) ((i : ℝ) + 1 / 2) m) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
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
  have hn := htiny x hxK1 q hq hqs c M hc i hi
  have hf := hdy x hxK2 q hq hqs c M hc i hi
  exact main_arith h3 (int52_zero _ _ _ _) hF hl1 hk1 hk2 hK1 hK2 (Real.exp_pos 8).le hD
    (Real.exp_pos _).le hn hf

end LeanLab.BHP1997.Fable1129M1CutNearProof
