/-
CLOUD S5 fable-20261129, BHP1997, unit `charprincipal`.
P0069 Baker Harman Pintz 1997, page 44, proof of Lemma 29, the principal character and
display 5.4. This file proves `Prep1121LowExc.leaf_char_principal` with its exact type, as
`leaf_char_principal_closed`, from material already proved in the lab:

* `S64LowExcCharNP.leaf_perron_window`, the truncated Perron formula at height `Y`, which
  holds for every character, the principal one included;
* `S64LowExcCharNP.leaf_mellin_mean_value`, the variant of [8] Harman Lemma 2 on `[-T, T]`;
* `DQLeaf518Split.lemma29_ineq_six`, the kernel bound
  `|((1+z)^s - 1)/s|^2 ≤ 324/(T2^2 + t^2)`.

Steps, all on page 44 of the paper:
1. `mellin_mean_value_interval`: the variant of [8] Lemma 2 on an arbitrary segment `[a, b]`
   of `t`, by the shift `t = c + u`, `c = (a+b)/2`, and `|y^(ic)| = 1`. The paper states the
   variant for a segment `[T, T']`, so this is the printed form.
2. `perron_tail_mean_square`: the mean square of a Perron integral over `[a, b]` is
   `≪ Y^2 ∫_a^b |G|^2/(T2^2+t^2)`, by step 1 and the kernel bound.
3. `perron_pointwise_three`: the Perron integral over `[-Y, Y]` minus its part over
   `[-T0, T0]`, which is `W(y, z)`, is the sum of the integrals over `[-Y, -T0]` and
   `[T0, Y]`.
4. `leaf_char_principal_closed`: the assembly, with `δχ0 = 1`.

AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.S64LowExcCharNonprincipal

namespace LeanLab.BHP1997.Fable1129CharPrincipal
open Classical Complex DecompC165b LowerShortC165
open scoped BigOperators
open MeasureTheory

/-- Page 44, proof of Lemma 29, the variant of [8] Harman 1982 Lemma 2 on an arbitrary
segment: for continuous `g` and `a ≤ b`,
`∫_{Y/2}^{3Y} |∫_a^b g(t) y^(1/2+it) dt|^2 dy ≤ K Y^2 ∫_a^b |g(t)|^2 dt`, with an absolute
constant `K`. P0069 prints the variant for a segment `[T, T']`. PROVED from the symmetric
form `S64LowExcCharNP.leaf_mellin_mean_value` by the shift `t = c + u`, `c = (a+b)/2`, and
`|y^(ic)| = 1` for `y > 0`. -/
theorem mellin_mean_value_interval :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 0 < Y → ∀ a b : ℝ, a ≤ b → ∀ g : ℝ → ℂ, Continuous g →
      ∫ y in (Y / 2)..(3 * Y),
          ‖∫ t in a..b, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        K * Y ^ 2 * ∫ t in a..b, ‖g t‖ ^ 2 := by
  obtain ⟨K, hK, hgen⟩ := S64LowExcCharNP.leaf_mellin_mean_value
  refine ⟨K, hK, fun Y hY a b hab g hg => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (b - a) / 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; linarith
  have ha : -T + c = a := by rw [hT, hc]; ring
  have hb : T + c = b := by rw [hT, hc]; ring
  have hgc : Continuous fun u : ℝ => g (u + c) := hg.comp (by fun_prop)
  have h := hgen Y hY T hT0 _ hgc
  have hR : ∫ u in (-T)..T, ‖g (u + c)‖ ^ 2 = ∫ t in a..b, ‖g t‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => ‖g t‖ ^ 2) c, ha, hb]
  have hL : ∫ y in (Y / 2)..(3 * Y),
        ‖∫ t in a..b, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∫ y in (Y / 2)..(3 * Y),
        ‖∫ u in (-T)..T, g (u + c) * (y : ℂ) ^ ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 < y := by
      rw [Set.uIcc_of_le (by linarith)] at hy
      linarith [hy.1]
    have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have h1 : ∫ t in (-T + c)..(T + c), g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        (y : ℂ) ^ ((c : ℂ) * I) *
          ∫ u in (-T)..T, g (u + c) * (y : ℂ) ^ ((1 / 2 : ℂ) + (u : ℂ) * I) := by
      rw [← intervalIntegral.integral_comp_add_right
        (fun t : ℝ => g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) c,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have he : (1 / 2 : ℂ) + ((u + c : ℝ) : ℂ) * I =
          (c : ℂ) * I + ((1 / 2 : ℂ) + (u : ℂ) * I) := by
        push_cast; ring
      show g (u + c) * (y : ℂ) ^ ((1 / 2 : ℂ) + ((u + c : ℝ) : ℂ) * I) = _
      rw [he, Complex.cpow_add _ _ hyne]
      ring
    have h2 : ‖(y : ℂ) ^ ((c : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      simp
    rw [ha, hb] at h1
    show ‖∫ t in a..b, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 = _
    rw [h1, norm_mul, h2, one_mul]
  rw [hL, ← hR]
  exact h

/-- Page 44, proof of Lemma 29, the step "(5.2) yields (5.4)" for one segment of `t`:
for a Dirichlet polynomial `G` over `J`, `0 ≤ z ≤ 1`, `z ≤ 6/T2` and `a ≤ b`, the mean square
over `y` in `[Y/2, 3Y]` of `(1/2π) ∫_a^b G(1/2+it) ((y+yz)^s - y^s)/s dt` is at most
`K Y^2 ∫_a^b |G(1/2+it)|^2/(T2^2+t^2) dt`. PROVED from `mellin_mean_value_interval` and the
kernel bound `DQLeaf518Split.lemma29_ineq_six`, with
`(y+yz)^s - y^s = y^s ((1+z)^s - 1)`. The proof follows
`S64LowExcCharNP.leaf_perron_mean_square`. -/
theorem perron_tail_mean_square :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (J : Finset ℕ) (c1 : ℕ → ℂ) (Y T2 z a b : ℝ), 0 < Y → 0 < T2 →
      0 ≤ z → z ≤ 1 → z ≤ 6 / T2 → a ≤ b →
        ∫ y in (Y / 2)..(3 * Y),
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in a..b,
              (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          K * Y ^ 2 *
            (∫ t in a..b,
              ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                (T2 ^ 2 + t ^ 2)) := by
  obtain ⟨K, hK, hgen⟩ := mellin_mean_value_interval
  set c : ℝ := ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K * (c * 324), by positivity,
    fun J c1 Y T2 z a b hY hT2 hz0 hz1' hzT hab => ?_⟩
  have h1z : (0 : ℝ) < 1 + z := by linarith
  have h1zne : (((1 + z : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast h1z.ne'
  have hs : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
  have hG := DQLeaf518Split.dirichlet_poly_continuous J c1
  have hc1 : Continuous fun t : ℝ => (((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    hs.const_cpow (Or.inl h1zne)
  have hgc : Continuous fun t : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    continuous_const.mul ((hG.mul (hc1.sub continuous_const)).div hs
      DQLeaf518Split.half_line_ne_zero)
  have hA := hgen Y hY a b hab _ hgc
  -- step A: rewrite the Perron integral
  have hEq : ∫ y in (Y / 2)..(3 * Y),
            ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ t in a..b,
                (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                    (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∫ y in (Y / 2)..(3 * Y),
        ‖∫ t in a..b,
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
              ((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
                ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 ≤ y := by
      rw [Set.uIcc_of_le (by linarith)] at hy
      linarith [hy.1]
    rw [← intervalIntegral.integral_const_mul]
    congr 2
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hm : ((y + y * z : ℝ) : ℂ) = ((y : ℝ) : ℂ) * (((1 + z : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hm, Complex.mul_cpow_ofReal_nonneg hy0 h1z.le]
    ring
  -- step C: the kernel bound
  have hk : ∀ t : ℝ, ‖(((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1‖ ^ 2 /
      ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ^ 2 ≤ 324 / (T2 ^ 2 + t ^ 2) := by
    intro t
    have h := DQLeaf518Split.lemma29_ineq_six (t := t) hz0 hz1' hT2 hzT
    rw [Complex.cpow_def_of_ne_zero h1zne, ← Complex.ofReal_log h1z.le,
      mul_comm (((Real.log (1 + z)) : ℝ) : ℂ)]
    exact h
  have hRc : Continuous fun t : ℝ =>
      ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2) :=
    (hG.norm.pow 2).div (by fun_prop) fun t => by positivity
  have hC : ∫ t in a..b,
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            ((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
              ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
      ∫ t in a..b, (c * 324) *
        (‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T2 ^ 2 + t ^ 2)) := by
    refine intervalIntegral.integral_mono_on hab ((hgc.norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hRc).intervalIntegrable _ _) fun t _ => ?_
    have hD : 0 < T2 ^ 2 + t ^ 2 := by positivity
    rw [norm_mul, norm_div, norm_mul, mul_pow, div_pow, mul_pow, ← hc]
    have hG0 : 0 ≤ ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
      positivity
    calc _ = c * ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 *
          (‖(((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1‖ ^ 2 /
            ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ^ 2) := by ring
      _ ≤ c * ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 *
          (324 / (T2 ^ 2 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left (hk t) (mul_nonneg hc0 hG0)
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at hC
  rw [hEq]
  calc _ ≤ _ := hA
    _ ≤ K * Y ^ 2 * ((c * 324) * ∫ t in a..b,
        ‖∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T2 ^ 2 + t ^ 2)) := by
      gcongr
    _ = _ := by ring

/-- Page 44, tacit in the paper: the square of a Perron integral over a compact segment of
`t` is interval integrable in `y` on `[Y/2, 3Y]`, since the integrand is continuous in
`(y, t)` for `y > 0`. -/
theorem perron_tail_integrable (J : Finset ℕ) (c1 : ℕ → ℂ) (e : ℂ) {Y z : ℝ} (a b : ℝ)
    (hY : 0 < Y) (hz : 0 ≤ z) :
    IntervalIntegrable (fun y : ℝ =>
      ‖e * ∫ t in a..b,
        (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
      volume (Y / 2) (3 * Y) := by
  have hG := DQLeaf518Split.dirichlet_poly_continuous J c1
  have hY2 : 0 < Y / 2 := by positivity
  have hmax : ∀ y : ℝ, 0 < max y (Y / 2) := fun y => lt_of_lt_of_le hY2 (le_max_right _ _)
  have hF : Continuous (Function.uncurry fun (y t : ℝ) =>
      (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((max y (Y / 2) + max y (Y / 2) * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          ((max y (Y / 2) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) /
        ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp only [Function.uncurry_def]
    refine Continuous.div ?_ (by fun_prop) fun p => DQLeaf518Split.half_line_ne_zero p.2
    refine Continuous.mul (hG.comp continuous_snd) (Continuous.sub ?_ ?_)
    · refine Continuous.cpow (by fun_prop) (by fun_prop) fun p => ?_
      have h1 := hmax p.1
      have h2 : 0 < max p.1 (Y / 2) + max p.1 (Y / 2) * z := by positivity
      exact Complex.ofReal_mem_slitPlane.mpr h2
    · refine Continuous.cpow (by fun_prop) (by fun_prop) fun p => ?_
      exact Complex.ofReal_mem_slitPlane.mpr (hmax p.1)
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hF a b
  have hcont : Continuous fun y : ℝ => ‖e * ∫ t in a..b,
      (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((max y (Y / 2) + max y (Y / 2) * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          ((max y (Y / 2) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) /
        ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    ((continuous_const.mul hI).norm.pow 2)
  refine (hcont.continuousOn.congr fun y hy => ?_).intervalIntegrable
  rw [Set.uIcc_of_le (by linarith)] at hy
  have hm : max y (Y / 2) = y := max_eq_left hy.1
  simp only [hm]

/-- Page 44, the tacit triangle step with three terms:
`|e + p + r|^2 ≤ 3 E^2 + 3 |p|^2 + 3 |r|^2` when `|e| ≤ E`. -/
theorem norm_sq_le_three (e p r : ℂ) {E : ℝ} (h : ‖e‖ ≤ E) :
    ‖e + p + r‖ ^ 2 ≤ 3 * E ^ 2 + 3 * ‖p‖ ^ 2 + 3 * ‖r‖ ^ 2 := by
  have h1 : ‖e + p + r‖ ≤ E + ‖p‖ + ‖r‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le e p])
  have h0 : 0 ≤ ‖e + p + r‖ := norm_nonneg _
  have he : 0 ≤ ‖e‖ := norm_nonneg _
  have hp : 0 ≤ ‖p‖ := norm_nonneg _
  have hr : 0 ≤ ‖r‖ := norm_nonneg _
  have h2 : ‖e + p + r‖ ^ 2 ≤ (E + ‖p‖ + ‖r‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (E - ‖p‖), sq_nonneg (E - ‖r‖), sq_nonneg (‖p‖ - ‖r‖)]

/-- Page 44, proof of Lemma 29 for `χ0`: the Perron integral over `[-Y, Y]` minus its part
over `[-T0, T0]`, which is `W(y, z)`, is the sum of the integrals over `[-Y, -T0]` and
`[T0, Y]`. So if the window sum `S` is within `E` of the full Perron integral, then
`|S - W|^2 ≤ 3 E^2 + 3 |P_1|^2 + 3 |P_2|^2` with `P_1`, `P_2` the two tail integrals. -/
theorem perron_pointwise_three (J : Finset ℕ) (c1 : ℕ → ℂ) (e S : ℂ) {y z Y T0 E : ℝ}
    (hy : 0 < y) (hz : 0 ≤ z)
    (hE : ‖S - e * ∫ t in (-Y)..Y,
        (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ E) :
    ‖S - e * ∫ t in (-T0)..T0,
        (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      3 * E ^ 2 +
        3 * ‖e * ∫ t in (-Y)..(-T0),
          (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
              (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        3 * ‖e * ∫ t in T0..Y,
          (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
              (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  have hyz : 0 < y + y * z := by positivity
  have hs : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by fun_prop
  have hG := DQLeaf518Split.dirichlet_poly_continuous J c1
  have hFc : Continuous fun t : ℝ =>
      (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    (hG.mul ((hs.const_cpow (Or.inl (by exact_mod_cast hyz.ne'))).sub
      (hs.const_cpow (Or.inl (by exact_mod_cast hy.ne'))))).div hs
      DQLeaf518Split.half_line_ne_zero
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ =>
      (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) volume u v :=
    fun u v => hFc.intervalIntegrable u v
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-Y) (-T0)) (hi (-T0) T0)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-Y) T0) (hi T0 Y)
  have h3 := norm_sq_le_three _
    (e * ∫ t in (-Y)..(-T0),
      (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))
    (e * ∫ t in T0..Y,
      (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) hE
  rw [← h2, ← h1] at h3
  convert h3 using 3
  ring

/-- The final real arithmetic of the assembly. -/
theorem final_arith {L I1 I2 R1 R2 Y P Kt K1 : ℝ}
    (hmono : L ≤ 3 * ((3 * Y - Y / 2) * (K1 ^ 2 * P)) + 3 * I1 + 3 * I2)
    (h1 : I1 ≤ Kt * Y ^ 2 * R1) (h2 : I2 ≤ Kt * Y ^ 2 * R2)
    (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hKt : 0 ≤ Kt) :
    L ≤ (3 * Kt + 8 * K1 ^ 2) * Y ^ 2 * (R1 + R2) +
      (3 * Kt + 8 * K1 ^ 2) * Y * P := by
  have hK1 : 0 ≤ K1 ^ 2 := sq_nonneg K1
  have hY2 : 0 ≤ Y ^ 2 := sq_nonneg Y
  have a1 : 0 ≤ K1 ^ 2 * (Y ^ 2 * (R1 + R2)) :=
    mul_nonneg hK1 (mul_nonneg hY2 (add_nonneg hR1 hR2))
  have a2 : 0 ≤ Kt * (Y * P) := mul_nonneg hKt (mul_nonneg hY hP)
  have a3 : 0 ≤ K1 ^ 2 * (Y * P) := mul_nonneg hK1 (mul_nonneg hY hP)
  nlinarith

/-- For large `x`, `T0 = exp((log x)^(1/3)) ≤ Y = x^(11/20+ε)`, the ordering of the segments
on page 44 of P0069. -/
theorem T0_le_Y {ε x : ℝ} (hε : 0 < ε) (hx : Real.exp 8 ≤ x) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : 8 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 8) hx
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log x := by linarith
  have h1 : Real.log x ≤ (Real.log x / 2) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [mul_nonneg hL0 hL0, mul_nonneg (mul_nonneg hL0 hL0) (by linarith : (0:ℝ) ≤ Real.log x - 8)]
  have h2 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 2 := by
    have := Real.rpow_le_rpow hL0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_mul (by linarith), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at this
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- PROVED: exactly the statement of `Prep1121LowExc.leaf_char_principal`, P0069 Baker Harman
Pintz 1997 page 44, proof of Lemma 29, the principal character and display 5.4. Here
`δχ0 = 1`; the window sum is the Perron integral over `[-Y, Y]` plus `O(Y^(1/100))`
pointwise by `S64LowExcCharNP.leaf_perron_window`; removing `W(y, z)`, the part over
`[-T0, T0]`, leaves the two tails, whose mean squares are bounded by
`perron_tail_mean_square`. -/
theorem leaf_char_principal_closed (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                  (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
            K * (x ^ (11 / 20 + ε)) ^ 2 *
              ((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                  ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                    ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
                (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
                  ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                    ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) +
            K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by
  obtain ⟨K1, hK1, C1, h1⟩ := S64LowExcCharNP.leaf_perron_window b hε hb
  obtain ⟨Kt, hKt, htail⟩ := perron_tail_mean_square
  refine ⟨3 * Kt + 8 * K1 ^ 2, by positivity,
    max (max C1 (Real.exp 8)) (max ((6 ^ 16 : ℝ) ^ ((11 / 20 + ε)⁻¹)) 1),
    fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hxC1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 8 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx6 : (6 ^ 16 : ℝ) ^ ((11 / 20 + ε)⁻¹) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha : 0 < 11 / 20 + ε := by linarith
  have hY6 : (6 : ℝ) ^ 16 ≤ x ^ (11 / 20 + ε) := by
    have h := Real.rpow_le_rpow (by positivity) hx6 ha.le
    rwa [Real.rpow_inv_rpow (by positivity) ha.ne'] at h
  have hY : 0 < x ^ (11 / 20 + ε) := lt_of_lt_of_le (by positivity) hY6
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := le_trans (by norm_num) hY6
  have hQ := S64LowExcCharNP.sieveQ_le_sixteenth hY1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQr : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hqQ
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := hq1.trans hqQr
  have hqQ0 : 0 < (q : ℝ) * sieveQ ε x := by positivity
  have hT2 : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY hqQ0
  have hz0 : 0 ≤ z := le_trans (div_nonneg (by positivity) (by positivity)) hz1
  have h16 : (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) * (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) =
      (x ^ (11 / 20 + ε)) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hY]; norm_num
  have h6qQ : 6 * q * (sieveQ ε x : ℝ) ≤ x ^ (11 / 20 + ε) := by
    have hQ0 : (0 : ℝ) ≤ sieveQ ε x := by positivity
    calc 6 * q * (sieveQ ε x : ℝ) ≤ 6 * ((x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) *
          (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ)) := by
          have := mul_le_mul (hqQr.trans hQ) hQ hQ0 (Real.rpow_nonneg hY.le _)
          nlinarith
      _ = 6 * (x ^ (11 / 20 + ε)) ^ (1 / 8 : ℝ) := by rw [h16]
      _ ≤ _ := S64LowExcCharNP.six_mul_eighth_le hY6
  have hz1' : z ≤ 1 := hz2.trans ((div_le_one hY).2 h6qQ)
  have hzT : z ≤ 6 / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) := by
    rw [div_div_eq_mul_div]
    calc z ≤ _ := hz2
      _ = _ := by ring
  have hT0Y := T0_le_Y hε hxe
  have hT0 : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
  have hδ : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  -- integrability of the left integrand
  have hS := DQLeaf518Split.leaf_lemma29_integrable b ε x hx1 q
    (1 : DirichletCharacter ℂ q) z hz0
  simp only [hδ, one_mul] at hS ⊢
  -- the two tails
  have hP1 := perron_tail_integrable (rightInterval ε x)
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (((2 * Real.pi : ℝ) : ℂ)⁻¹) (-x ^ (11 / 20 + ε)) (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))
    hY hz0
  have hP2 := perron_tail_integrable (rightInterval ε x)
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (((2 * Real.pi : ℝ) : ℂ)⁻¹) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε))
    hY hz0
  have hM1 := htail (rightInterval ε x)
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (x ^ (11 / 20 + ε)) (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) z
    (-x ^ (11 / 20 + ε)) (-Real.exp (Real.log x ^ (1 / 3 : ℝ))) hY hT2 hz0 hz1' hzT
    (by linarith)
  have hM2 := htail (rightInterval ε x)
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (x ^ (11 / 20 + ε)) (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) z
    (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hY hT2 hz0 hz1' hzT hT0Y
  have hpt : ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)), _ ≤ _ :=
    fun y hy => perron_pointwise_three (rightInterval ε x)
      (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) _ (T0 := Real.exp (Real.log x ^ (1 / 3 : ℝ)))
      (lt_of_lt_of_le (by positivity) hy.1) hz0
      (h1 x hxC1 q hq hqQ z hz1 hz2 1 y hy.1 hy.2)
  have hmono := intervalIntegral.integral_mono_on hab hS
    (((intervalIntegrable_const (c := 3 * (K1 * (x ^ (11 / 20 + ε)) ^ (1 / 100 : ℝ)) ^ 2)).add
      (hP1.const_mul 3)).add (hP2.const_mul 3)) hpt
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_const (c := 3 * (K1 * (x ^ (11 / 20 + ε)) ^ (1 / 100 : ℝ)) ^ 2)).add
        (hP1.const_mul 3)) (hP2.const_mul 3),
    intervalIntegral.integral_add intervalIntegrable_const (hP1.const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hR2 : ((x ^ (11 / 20 + ε)) ^ (1 / 100 : ℝ)) ^ 2 = (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]
    norm_num
  rw [mul_pow, hR2] at hmono
  refine final_arith hmono hM1 hM2 ?_ ?_ hY.le (Real.rpow_nonneg hY.le _) hKt
  · exact intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  · exact intervalIntegral.integral_nonneg hT0Y fun t _ => by positivity

end LeanLab.BHP1997.Fable1129CharPrincipal

namespace LeanLab.BHP1997.Prep1121LowExc
open Classical Complex DecompC165b LowerShortC165
open scoped BigOperators
open MeasureTheory

/-- page 44, proof of Lemma 29, the principal character and display 5.4. P0069 Baker
Harman Pintz 1997: by [30] Lemma 3.19 as in the case of `F`, the window sum of `b χ0` minus
`W(y, z)` is the Perron integral over `[1/2+iT0, 1/2+iY]` and `[1/2-iY, 1/2-iT0]` plus
`O(Y^ε)`; "Similarly (5.2) yields (5.4)", by the variant of [8] Lemma 2 on page 44 and the
kernel bound, the mean square of those two integrals is
`≪ Y^2 ∫_{[-Y,Y] \ [-T0,T0]} |G(1/2+it, χ0)|^2 / (T2^2 + t^2) dt`. Here `δχ0 = 1`. The
Perron error is taken with `ε = 1/100`. The constants depend only on `b` and `ε`. -/
theorem leaf_char_principal (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                  (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
            K * (x ^ (11 / 20 + ε)) ^ 2 *
              ((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                  ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                    ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
                (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
                  ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                    ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) +
            K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) :=
  Fable1129CharPrincipal.leaf_char_principal_closed b hε hb

end LeanLab.BHP1997.Prep1121LowExc

namespace LeanLab.BHP1997.Fable1129CharPrincipal

/-- Twin check: the closed theorem has exactly the type of the open LEAF
`Prep1121LowExc.leaf_char_principal`. -/
example : type_of% @leaf_char_principal_closed =
    type_of% @Prep1121LowExc.leaf_char_principal := rfl

end LeanLab.BHP1997.Fable1129CharPrincipal
