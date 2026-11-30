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
import LeanLab.BHP1997.Fable1129M1CutSteps

namespace LeanLab.BHP1997.Fable1129M1CutNearLeafs
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open Fable1129M1Cut Fable1129M1CutSteps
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
  sorry

end LeanLab.BHP1997.Fable1129M1CutNearLeafs
