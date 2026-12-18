/-
BHP1997, burst-20261129, unit S2-24c. The LEAF `route1129_leaf_523` of
Route1129ConditionIvSpecific, P0069 page 52 display 5.23, split into three smaller pieces with a
sorry free assembly; two pieces are proved, one LEAF is left.

Paper: Baker, Harman, Pintz 1997, the chapter P0069. Page 52: "Another consequence of (5.21)" is
display 5.23, and 5.21 is "The proof of (4.4) yields", page 25. The proof there is: on the
segment `s = 1/2 + it`, `|t| <= T0`, one has
`((y + yz)^s - y^s) / s = z y^s + O(|s| y^(1/2) z^2)`, and `G(s, χ0)` is `O(Y^(1/2))` since the
family is bounded, so `W(y, z) - z H(y)` is `O(T0^2 Y z^2)` pointwise for `y` between `Y/2` and
`3Y`. Squaring and integrating over `y` gives `O(T0^4 Y^3 z^4)`, and with `z <= 6qQ/Y` and
`(qQ)^2 <= Q^4 <= Y^(1/4)` this is far below `(qQ)^2 Y L^(-A)`, because
`T0^4 = exp(4 L^(1/3))` is below every power of `Y`.

The three pieces:
1. `route1129_leaf_523_pointwise`, the pointwise bound `O(T0^2 Y z^2)`, the one LEAF left with
   sorry, MEDIUM;
2. `route1129_leaf_523_continuity`, continuity in `y` of the two truncated Perron integrals,
   which gives the integrability clause, PROVED;
3. `route1129_leaf_523_size`, the final size comparison, PROVED.

The assembly `route1129_leaf_523_of_leaves` has exactly the statement of `route1129_leaf_523`,
checked by `type_of%` at the end. It bounds the integral of the square by the square of the
pointwise bound times the length `3Y - Y/2`, and gets integrability from continuity on the
compact interval, which lies in the positive reals.

No new definition. No existing statement touched. CONDITIONAL on the one leaf left.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129ConditionIvSpecific

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

/-- LEAF: P0069 page 52 display 5.21, "The proof of (4.4) yields", page 25 around display 4.4,
the pointwise form: for `y` between `Y/2` and `3Y` the difference `W(y, z) - z H(y)` is at most
`K T0^2 Y z^2` in norm, `T0 = exp(L^(1/3))`. Steps: `|((1+z)^s - 1)/s - z| <= K0 |s| z^2` on
`Re s = 1/2` when `|s| z <= 1`, true for large `x` since `z <= 6 Q^2 / Y`; `|G(1/2 + it)|` is at
most `2 B Y^(1/2)` with `B = (|v|/c)(1 + 18 + 18^2 + 18^3)`; `|y^s| = y^(1/2)`; and the segment
has length `2 T0` with `|s| <= 2 T0`. MEDIUM. -/
theorem route1129_leaf_523_pointwise
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∃ K : ℝ, ∀ x : ℝ, K ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
            ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
                z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ≤
              K * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2 := by
  exact route1129_523_pointwise_proved hε hε8 v hc hDc

/-- The point `1/2 + it` of the critical line is not zero. PROVED. -/
theorem route1129_half_line_ne_zero (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The parametrisation `t -> 1/2 + it` is continuous. PROVED. -/
theorem route1129_half_line_continuous : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by
  fun_prop

/-- P0069 page 43, Lemma 29: `G(1/2 + it, χ0)` is a finite sum, so it is continuous in `t`.
PROVED. -/
theorem route1129G_half_line_continuous (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) :
    Continuous (fun t : ℝ => route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  unfold route1129G
  refine continuous_finsetSum _ (fun m _ => ?_)
  by_cases hm : (m : ℂ) = 0
  · have : ∀ t : ℝ, (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := fun t => by
      rw [hm, Complex.zero_cpow (route1129_half_line_ne_zero t)]
    simp only [this, div_zero]
    exact continuous_const
  · refine Continuous.div continuous_const
      (Continuous.const_cpow route1129_half_line_continuous (Or.inr route1129_half_line_ne_zero)) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hm h.1

/-- For positive real `y`, `y^s = exp(s log y)`. PROVED. -/
theorem route1129_cpow_pos_eq {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp (s * (Real.log y : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le, mul_comm]

/-- P0069 page 25, the proof of display 4.4, used for display 5.21 on page 52: for `|s| >= 1/2`,
`z >= 0` and `|s| z <= 1` one has `|((1+z)^s - 1)/s - z| <= 3 |s| z^2`. This is the first of the
four steps of the LEAF `route1129_leaf_523_pointwise`; it is not yet used by the assembly.
Proof: with `w = s log(1+z)`, `|e^w - 1 - w| <= |w|^2`, and `z/(1+z) <= log(1+z) <= z`.
PROVED. -/
theorem route1129_cpow_sub_one_div_sub_le {s : ℂ} {z : ℝ} (hs : 1 / 2 ≤ ‖s‖) (hz : 0 ≤ z)
    (hsz : ‖s‖ * z ≤ 1) :
    ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤ 3 * ‖s‖ * z ^ 2 := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  have hs0 : 0 < ‖s‖ := by linarith
  have hsne : s ≠ 0 := norm_pos_iff.1 hs0
  set l : ℝ := Real.log (1 + z) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by linarith)
  have hlz : l ≤ z := by
    have := Real.log_le_sub_one_of_pos h1z
    linarith
  have hlow : z - l ≤ z ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos h1z
    have e : z - (1 - (1 + z)⁻¹) = z ^ 2 / (1 + z) := by
      field_simp; ring
    have h2 : z ^ 2 / (1 + z) ≤ z ^ 2 := div_le_self (sq_nonneg z) (by linarith)
    linarith
  set w : ℂ := s * (l : ℂ) with hw
  have hwn : ‖w‖ = ‖s‖ * l := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn]
    exact le_trans (mul_le_mul_of_nonneg_left hlz hs0.le) hsz
  have hexp := Complex.norm_exp_sub_one_sub_id_le hw1
  have e : (Complex.exp w - 1) / s - (z : ℂ) =
      (Complex.exp w - 1 - w) / s + (((l - z : ℝ)) : ℂ) := by
    rw [hw]; push_cast; field_simp; ring
  rw [route1129_cpow_pos_eq h1z, e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have h3 : ‖Complex.exp w - 1 - w‖ / ‖s‖ ≤ ‖s‖ * z ^ 2 := by
    rw [div_le_iff₀ hs0]
    refine le_trans hexp ?_
    rw [hwn]
    have : l ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hl0 hlz 2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖s‖)]
  have h4 : z ^ 2 ≤ 2 * ‖s‖ * z ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg z)]
  linarith

/-- P0069 page 43 Lemma 29 and page 52 after display 5.21: the functions `W(y, z)` and `H(y)`
are integrals over the compact segment `|t| <= T0` of integrands continuous in `(y, t)` for
`y > 0` and `z >= 0`, since `G(s, χ0)` is a finite sum; so both are continuous in `y` on the
positive reals. Any coefficient family. This is the integrability the paper uses silently in
display 5.23. Proof: with `u = log y` both are continuous functions of `u`, by continuity of a
parametric integral. PROVED. -/
theorem route1129_leaf_523_continuity
    (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun y : ℝ => route1129W ε b x q y z) (Set.Ioi 0) ∧
      ContinuousOn (fun y : ℝ => route1129H ε b x q y) (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun y hy => ne_of_gt hy)
  constructor
  · set gW : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * ((u + Real.log (1 + z) : ℝ) : ℂ)) -
            Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))) / ((1 / 2 : ℂ) + (t : ℂ) * I)
      with hgW
    have hg : Continuous gW := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      have hG := (route1129G_half_line_continuous ε b x q).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      have hs := route1129_half_line_continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      refine Continuous.div (hG.mul ?_) hs (fun p => route1129_half_line_ne_zero p.2)
      refine Continuous.sub ?_ ?_
      · exact Complex.continuous_exp.comp (hs.mul (Complex.continuous_ofReal.comp
          (continuous_fst.add continuous_const)))
      · exact Complex.continuous_exp.comp (hs.mul (Complex.continuous_ofReal.comp continuous_fst))
    refine (hg.comp_continuousOn hlog).congr (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    have h1z : (0 : ℝ) < 1 + z := by linarith
    have hyz : y + y * z = y * (1 + z) := by ring
    have hyz0 : 0 < y + y * z := by rw [hyz]; exact mul_pos hy0 h1z
    simp only [route1129W, hgW, Function.comp]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [route1129_cpow_pos_eq hyz0, route1129_cpow_pos_eq hy0, hyz, Real.log_mul hy0.ne' h1z.ne']
  · set gH : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I) *
          Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ)) with hgH
    have hg : Continuous gH := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      have hG := (route1129G_half_line_continuous ε b x q).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      have hs := route1129_half_line_continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      exact hG.mul (Complex.continuous_exp.comp
        (hs.mul (Complex.continuous_ofReal.comp continuous_fst)))
    refine (hg.comp_continuousOn hlog).congr (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    simp only [route1129H, hgH, Function.comp]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [route1129_cpow_pos_eq hy0]

/-- The algebra of the last step of P0069 page 52 display 5.23, with the powers of `Y` and of
`L` as free variables: from `z <= 6P/Y`, `P^2 <= Y4`, `T^4 LA <= c0 Y74` and `Y74 Y4 = Y^2` the
square of `K T^2 Y z^2` times `3Y - Y/2` is at most `3240 K^2 c0 P^2 Y / LA`. PROVED. -/
theorem route1129_leaf_523_size_algebra {K T Y z P LA c0 Y74 Y4 : ℝ}
    (hY : 0 < Y) (hz0 : 0 ≤ z) (hz : z ≤ 6 * P / Y) (hP : P ^ 2 ≤ Y4)
    (hc0 : 0 ≤ c0) (hY74 : 0 ≤ Y74) (_hT : 0 ≤ T)
    (hTL : T ^ 4 * LA ≤ c0 * Y74) (hYY : Y74 * Y4 = Y ^ 2) (hLA : 0 < LA) :
    (K * T ^ 2 * Y * z ^ 2) ^ 2 * (3 * Y - Y / 2) ≤ 3240 * K ^ 2 * c0 * P ^ 2 * Y * LA⁻¹ := by
  have hz2 : z ^ 2 ≤ 36 * P ^ 2 / Y ^ 2 := by
    have := pow_le_pow_left₀ hz0 hz 2
    rwa [div_pow, mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num] at this
  have hz4 : z ^ 4 ≤ 1296 * (P ^ 2 * Y4) / Y ^ 4 := by
    have h := pow_le_pow_left₀ (sq_nonneg z) hz2 2
    have e : (36 * P ^ 2 / Y ^ 2) ^ 2 = 1296 * (P ^ 2 * P ^ 2) / Y ^ 4 := by
      field_simp; ring
    have h3 : 1296 * (P ^ 2 * P ^ 2) / Y ^ 4 ≤ 1296 * (P ^ 2 * Y4) / Y ^ 4 := by
      gcongr
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := e
      _ ≤ _ := h3
  have hT4 : T ^ 4 ≤ c0 * Y74 / LA := by
    rw [le_div_iff₀ hLA]; exact hTL
  have hY4 : 0 ≤ Y4 := le_trans (sq_nonneg P) hP
  have hA : 0 ≤ 5 / 2 * K ^ 2 * Y ^ 3 := by positivity
  have hB : 0 ≤ 1296 * (P ^ 2 * Y4) / Y ^ 4 := by positivity
  calc (K * T ^ 2 * Y * z ^ 2) ^ 2 * (3 * Y - Y / 2)
      = (5 / 2 * K ^ 2 * Y ^ 3) * (T ^ 4 * z ^ 4) := by ring
    _ ≤ (5 / 2 * K ^ 2 * Y ^ 3) * ((c0 * Y74 / LA) * (1296 * (P ^ 2 * Y4) / Y ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul hT4 hz4 (by positivity) (by positivity)
    _ = 3240 * K ^ 2 * c0 * P ^ 2 * (Y74 * Y4) * LA⁻¹ / Y := by
        field_simp; ring
    _ = 3240 * K ^ 2 * c0 * P ^ 2 * Y * LA⁻¹ := by
        rw [hYY]; field_simp

/-- P0069 page 52 display 5.23, the last step, the size comparison: the square of the
pointwise bound `K T0^2 Y z^2` times the length `3Y - Y/2` of the range of `y` is at most
`C (qQ)^2 Y L^(-A)`. With `z <= 6qQ/Y` the left side is at most
`3240 K^2 T0^4 (qQ)^4 / Y`, and `(qQ)^2 <= Q^4 <= Y^(1/4)` by the definition of `sieveQ`,
page 3, while `T0^4 = exp(4 L^(1/3)) <= x^(2/5)` once `L >= 64` and
`L^A <= (2A)^A x^(1/2)`, and `x^(9/10) <= Y^(7/4)`. The constant is
`max (3240 K^2 (2A)^A) (exp 64)`. PROVED. -/
theorem route1129_leaf_523_size
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (K : ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (K * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2) ^ 2 *
              (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  refine ⟨max (3240 * K ^ 2 * (2 * A) ^ A) (Real.exp 64), fun x hx q hq1 hqQ z hzl hzu => ?_⟩
  have hx64 : Real.exp 64 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx64
  have hx0 : (0 : ℝ) < x := by linarith
  have hL64 : (64 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx64
  have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hY1 : (1 : ℝ) ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have hY0 : (0 : ℝ) < Y := by linarith
  -- the size of Q
  have hQ : (sieveQ ε x : ℝ) ≤ Y ^ (1 / 16 : ℝ) := by
    unfold sieveQ
    have h0 : 0 ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
    refine le_trans (Nat.floor_le (by positivity)) ?_
    refine le_trans (half_le_self h0) ?_
    rw [← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hY16 : (0 : ℝ) ≤ Y ^ (1 / 16 : ℝ) := Real.rpow_nonneg hY0.le _
  have hQ0 : (0 : ℝ) ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hqQ' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
  have hP0 : (0 : ℝ) ≤ (q : ℝ) * sieveQ ε x := mul_nonneg hq0 hQ0
  have hPle : (q : ℝ) * sieveQ ε x ≤ (Y ^ (1 / 16 : ℝ)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_trans hqQ' hQ) hQ hQ0 hY16
  have hP2 : ((q : ℝ) * sieveQ ε x) ^ 2 ≤ Y ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hP0 hPle 2
    have e : ((Y ^ (1 / 16 : ℝ)) ^ 2) ^ 2 = Y ^ (1 / 4 : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    rwa [e] at h
  have hYY : Y ^ (7 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y ^ 2 := by
    rw [← Real.rpow_add hY0, show (7 / 4 : ℝ) + 1 / 4 = 2 by norm_num, Real.rpow_two]
  -- the size of T0
  set t : ℝ := Real.log x ^ (1 / 3 : ℝ) with htdef
  have ht0 : 0 ≤ t := Real.rpow_nonneg hL0 _
  have ht3 : t ^ 3 = Real.log x := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  have ht4 : 4 ≤ t := by
    by_contra h
    have h' : t < 4 := lt_of_not_ge h
    have := pow_lt_pow_left₀ h' ht0 (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have h4t : 4 * t ≤ Real.log x * (2 / 5) := by
    have : 0 ≤ t * (t ^ 2 - 16) := mul_nonneg ht0 (by nlinarith)
    nlinarith
  have hT4 : Real.exp t ^ 4 ≤ x ^ (2 / 5 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    exact h4t
  have hδ : (0 : ℝ) < 1 / (2 * A) := by positivity
  have hLA : Real.log x ^ A ≤ (2 * A) ^ A * x ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div hx0.le hδ
    have e1 : x ^ (1 / (2 * A)) / (1 / (2 * A)) = 2 * A * x ^ (1 / (2 * A)) := by
      field_simp
    rw [e1] at h1
    have h2 := Real.rpow_le_rpow hL0 h1 hA.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
      show 1 / (2 * A) * A = 1 / 2 by field_simp] at h2
    exact h2
  have hLApos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos _
  have hc0 : (0 : ℝ) ≤ (2 * A) ^ A := Real.rpow_nonneg (by positivity) _
  have hxY : x ^ (2 / 5 : ℝ) * x ^ (1 / 2 : ℝ) ≤ Y ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hx0, hYdef, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  have hTL : Real.exp t ^ 4 * Real.log x ^ A ≤ (2 * A) ^ A * Y ^ (7 / 4 : ℝ) := by
    calc Real.exp t ^ 4 * Real.log x ^ A
        ≤ x ^ (2 / 5 : ℝ) * ((2 * A) ^ A * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul hT4 hLA hLApos.le (Real.rpow_nonneg hx0.le _)
      _ = (2 * A) ^ A * (x ^ (2 / 5 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxY hc0
  have hz0 : 0 ≤ z := le_trans (by positivity) hzl
  have hzu' : z ≤ 6 * ((q : ℝ) * sieveQ ε x) / Y := by
    rw [← mul_assoc]; exact hzu
  have hmain := route1129_leaf_523_size_algebra (K := K) hY0 hz0 hzu' hP2 hc0
    (Real.rpow_nonneg hY0.le _) (Real.exp_pos t).le hTL hYY hLApos
  rw [Real.rpow_neg hL0]
  refine le_trans hmain ?_
  have hC : 3240 * K ^ 2 * (2 * A) ^ A ≤ max (3240 * K ^ 2 * (2 * A) ^ A) (Real.exp 64) :=
    le_max_left _ _
  have hnn : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * (Real.log x ^ A)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hC hnn]

/-- P0069 page 52 display 5.23 from the three pieces above: the mean square over `y` of
`W(y, z) - z H(y)` is at most `C (qQ)^2 Y L^(-A)`, with integrability. The integral of the square
is at most the square of the pointwise bound times the length of the range, and integrability
comes from continuity on the compact range inside the positive reals. No sorry of its own;
CONDITIONAL on the one LEAF `route1129_leaf_523_pointwise`. Same statement as
`route1129_leaf_523`. -/
theorem route1129_leaf_523_of_leaves
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          IntervalIntegrable (fun y => ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z - z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z - z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hK⟩ := route1129_leaf_523_pointwise hε hε8 v hc hDc
  obtain ⟨C1, hC1⟩ := route1129_leaf_523_size hε hε8 K A hA
  refine ⟨max C1 (max K 1), fun x hx q hq1 hqQ z hzl hzu => ?_⟩
  have hxC1 : C1 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : K ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := le_trans (by positivity) hzl
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  set f : ℝ → ℝ := fun y =>
    ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
      z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 with hf
  obtain ⟨hWc, hHc⟩ := route1129_leaf_523_continuity ε
    (upperNormCoeff ε (fun x m => v / D x m)) x q hz0
  have hsub : Set.uIcc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have := hy.1
    show (0 : ℝ) < y
    linarith
  have hcont : ContinuousOn f (Set.uIcc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) :=
    (((hWc.sub (continuousOn_const.mul hHc)).norm).pow 2).mono hsub
  have hint : IntervalIntegrable f volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) :=
    hcont.intervalIntegrable
  refine ⟨hint, ?_⟩
  set M : ℝ := K * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2 with hM
  have hpt : ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)), f y ≤ M ^ 2 := by
    intro y hy
    have h := hK x hxK q hq1 hqQ z hzl hzu y hy.1 hy.2
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hmono := intervalIntegral.integral_mono_on hab hint
    (intervalIntegrable_const (c := M ^ 2)) hpt
  have hconst : ∫ _y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), M ^ 2 =
      M ^ 2 * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsize := hC1 x hxC1 q hq1 hqQ z hzl hzu
  have hCle : C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max C1 (max K 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    have h1 : C1 ≤ max C1 (max K 1) := le_max_left _ _
    have h2 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  calc ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), f y
      ≤ ∫ _y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), M ^ 2 := hmono
    _ = M ^ 2 * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := hconst
    _ ≤ C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hsize
    _ ≤ _ := hCle

/-- The assembly has exactly the statement of the unit `route1129_leaf_523`. -/
example : type_of% @route1129_leaf_523 := @route1129_leaf_523_of_leaves

end LeanLab.BHP1997.DecompC165d
