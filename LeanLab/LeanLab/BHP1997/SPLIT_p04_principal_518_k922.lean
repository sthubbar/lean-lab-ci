/-
Split of the sealed statement p04_principal_518_k922 into four smaller leaves:
the interval integrability of the squared window difference, the Plancherel and kernel
transfer bound, the weighted frequency mean square bound, and the high frequency tail.
The assembly theorem p04_principal_518_k922_split has the same statement and follows
from the four leaves without using the sealed theorem. New file, no new definition, no
existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrincipalLinearization
import LeanLab.BHP1997.Lemma29PerronCore
import LeanLab.BHP1997.Task795HilbertMVT
import LeanLab.BHP1997.Decomp386c
import LeanLab.BHP1997.Route1129ConditionIvSpecific
import LeanLab.BHP1997.P04PrincipalPlancherel

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

private theorem half_line_ne_zero_k7q2 (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem dirichlet_poly_continuous_k7q2 (J : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ m ∈ J, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  refine continuous_finsetSum _ fun m _ => ?_
  by_cases hm : (m : ℂ) = 0
  · have : (fun t : ℝ => c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = fun _ => 0 := by
      funext t; rw [hm, Complex.zero_cpow (half_line_ne_zero_k7q2 t)]; simp
    rw [this]; exact continuous_const
  · refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hm)) fun t => ?_
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (half_line_ne_zero_k7q2 t)).mpr hm

private theorem window_difference_integrable_aux_k7q2 (J : Finset ℕ) (c c1 : ℕ → ℂ) (d e : ℂ)
    {a b T z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 ≤ T) (hz : 0 ≤ z) :
    IntervalIntegrable (fun y =>
      ‖(∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m) -
        d * (e * ∫ t in (-T)..T,
          (∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
              (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2)
      volume a b := by
  set G : ℝ → ℂ := fun t => ∑ m ∈ J, c1 m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hG
  set F : ℝ → ℝ → ℂ := fun y t => G t *
      ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I) with hF
  set S : ℝ → ℂ := fun y =>
    ∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m with hS
  show IntervalIntegrable (fun y => ‖S y - d * (e * ∫ t in (-T)..T, F y t)‖ ^ 2) volume a b
  have hGc : Continuous G := dirichlet_poly_continuous_k7q2 J c1
  have hSm : Measurable S := by
    have : S = fun y => ∑ m ∈ J, if (y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) then c m else 0 := by
      funext y; simp only [hS, Finset.sum_filter]
    rw [this]
    refine Finset.measurable_sum _ fun m _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (f := fun y : ℝ => y) (g := fun _ : ℝ => (m : ℝ))
      measurable_id measurable_const).inter
      (measurableSet_le (f := fun _ : ℝ => (m : ℝ)) (g := fun y : ℝ => y + y * z)
        measurable_const (by fun_prop))
  have hSb : ∀ y, ‖S y‖ ≤ ∑ m ∈ J, ‖c m‖ := fun y =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _)
  have hFm : Measurable (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    have := hGc.measurable
    fun_prop
  have hWm : StronglyMeasurable (fun y => ∫ t in (-T)..T, F y t) := by
    have : (fun y => ∫ t in (-T)..T, F y t) =
        fun y => ∫ t, F y t ∂(volume.restrict (Set.Ioc (-T) T)) := by
      funext y; exact intervalIntegral.integral_of_le (by linarith)
    rw [this]
    exact hFm.stronglyMeasurable.integral_prod_right
  have hFc : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc (-T) T) := by
    intro p hp
    have hp1 : 0 < p.1 := lt_of_lt_of_le ha hp.1.1
    have hp2 : 0 < p.1 + p.1 * z := by positivity
    apply ContinuousAt.continuousWithinAt
    simp only [hF, Function.uncurry_def]
    refine ContinuousAt.div ?_ (by fun_prop) (half_line_ne_zero_k7q2 p.2)
    refine ContinuousAt.mul (hGc.continuousAt.comp (by fun_prop)) (ContinuousAt.sub ?_ ?_)
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
        (Complex.ofReal_mem_slitPlane.mpr hp2)
    · exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
        (Complex.ofReal_mem_slitPlane.mpr hp1)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFc
  have hWb : ∀ y ∈ Set.Icc a b, ‖∫ t in (-T)..T, F y t‖ ≤ K * |T - -T| := by
    intro y hy
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' : t ∈ Set.Icc (-T) T := by
      rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
    exact hK (y, t) ⟨hy, ht'⟩
  set M : ℝ := ((∑ m ∈ J, ‖c m‖) + ‖d‖ * (‖e‖ * (K * |T - -T|))) ^ 2 with hM
  refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const ?_ ?_
  · exact ((hSm.sub (measurable_const.mul (measurable_const.mul hWm.measurable))).norm.pow_const
      2).aestronglyMeasurable
  · rw [Set.uIoc_of_le hab]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
    have hy' : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2⟩
    have h1 : ‖S y - d * (e * ∫ t in (-T)..T, F y t)‖ ≤
        (∑ m ∈ J, ‖c m‖) + ‖d‖ * (‖e‖ * (K * |T - -T|)) := by
      calc _ ≤ ‖S y‖ + ‖d * (e * ∫ t in (-T)..T, F y t)‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact hSb y
          · exact hWb y hy'
    simp only [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- LEAF: the interval integrability clause of the window estimate: on the whole window
[Y / 2, 3 Y], the squared norm of the finite moving window sum minus the truncated
Perron integral is interval integrable. -/
theorem leaf_518_window_difference_integrable_k7q2
    {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q) (lam : ℝ → ℕ → ℝ) :
    ∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 < z →
      let Y := x ^ (11 / 20 + ε)
      let G : ℂ → ℂ := fun s =>
        ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε lam x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
      let W : ℝ → ℂ := fun y =>
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
            G ((1 / 2 : ℂ) + (t : ℂ) * I) *
              ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
      IntervalIntegrable (fun y =>
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε lam x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2) volume
        (Y / 2) (3 * Y) := by
  intro x hx z hz
  dsimp only
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ha : 0 < 11 / 20 + ε := by linarith
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hapos : 0 < x ^ (11 / 20 + ε) / 2 := by positivity
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by nlinarith
  have hT : 0 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have h := window_difference_integrable_aux_k7q2 (J := rightInterval ε x)
    (c := fun m => (upperNormCoeff ε lam x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (c1 := fun m => (upperNormCoeff ε lam x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (d := (((2 * Real.pi : ℝ) : ℂ)⁻¹)) (e := 1)
    (a := x ^ (11 / 20 + ε) / 2) (b := 3 * x ^ (11 / 20 + ε))
    (T := Real.exp (Real.log x ^ (1 / 3 : ℝ))) (z := z) hapos hab hT hz.le
  simpa only [one_mul, mul_one] using h


/-- LEAF: the Plancherel transfer and kernel bound: the mean square over y in [Y / 2, 3 Y]
of the window difference is at most a constant times Y squared times the weighted frequency
integral split into the middle band [T0, Y] and the two high frequency tails at height Y. -/
theorem leaf_518_plancherel_bound_k7q2
    {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q) (lam : ℝ → ℕ → ℝ)
    {x z T2 : ℝ} (hx : 1 ≤ x) (hz0 : 0 < z) (hz2 : z ≤ 6 / T2) (hT2 : 1 ≤ T2)
    (hT0 : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)) :
    let Y := x ^ (11 / 20 + ε)
    let G : ℂ → ℂ := fun s =>
      ∑ m ∈ rightInterval ε x,
        (upperNormCoeff ε lam x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
    let W : ℝ → ℂ := fun y =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          G ((1 / 2 : ℂ) + (t : ℂ) * I) *
            ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
              (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
    ∫ y in (Y / 2)..(3 * Y),
      ‖(∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (upperNormCoeff ε lam x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2 ≤
      (9 * Y ^ 2 / (2 * Real.pi)) *
        (36 * ((∫ t in (-Y)..(-(Real.exp (Real.log x ^ (1 / 3 : ℝ)))),
            ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) +
          (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..Y,
            ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2))) +
          16 * ((∫ t in Set.Ici Y,
            ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) +
          (∫ t in Set.Iic (-Y),
            ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume))) := by
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hm (m : ℕ) (hm' : m ∈ rightInterval ε x) : 0 < m := by
    have := (Finset.mem_Ioc.mp hm').1
    omega
  exact p04_518_plancherel_full_task976 (rightInterval ε x)
    (fun m => (upperNormCoeff ε lam x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    hm hY hz0.le (Real.exp_pos _).le hT0 hT2 hz2

/-- LEAF: the weighted frequency mean square estimate for the rescaled upper weight at the
principal character, on the band between T0 and Y, with the weight 1 / (T2 squared + t squared). -/
theorem leaf_518_display52_weighted_k7q2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T0 := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T2 := Y / ((q : ℝ) * (sieveQ ε x : ℝ))
      let G : ℂ → ℂ := fun s =>
        ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
      (∫ t in (-Y)..(-T0),
          ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) +
        (∫ t in T0..Y,
          ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) ≤
        C * (Y / T2 ^ 2) * Real.log x ^ (-A) := by
  sorry

open Set Filter in
/-- P0069 page 44, the auxiliary tail estimate used above height Y.
A nonnegative continuous function with a linear bound on its primitive
has an integrable inverse square weighted tail with the stated bound. -/
theorem p04_518_dyadic_tail_task976 (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t) {C Y : ℝ} (hY : 0 < Y) (hC : 0 ≤ C)
    (hm : ∀ T, Y ≤ T → ∫ t in 0..T, f t ≤ C * T) :
    IntegrableOn (fun t => f t / t ^ 2) (Ioi Y) ∧
      (∫ t in Ioi Y, f t / t ^ 2) ≤ 4 * C / Y := by
  have hInt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => f t / t ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hf.continuousOn.div ((continuous_pow 2).continuousOn) (fun t ht =>
      pow_ne_zero _ (ha.trans_le ht.1).ne')
  have hStep (u : ℝ) (hu : Y ≤ u) :
      ∫ t in u..(2 * u), f t / t ^ 2 ≤ 2 * C / u := by
    have hu0 : 0 < u := hY.trans_le hu
    have huu : u ≤ 2 * u := by linarith
    have huY : Y ≤ 2 * u := hu.trans huu
    have hpt (t : ℝ) (ht : t ∈ Icc u (2 * u)) :
        f t / t ^ 2 ≤ f t / u ^ 2 :=
      div_le_div_of_nonneg_left (hf0 t) (by positivity)
        (pow_le_pow_left₀ hu0.le ht.1 2)
    have hseg : (∫ t in u..(2 * u), f t) ≤ ∫ t in 0..(2 * u), f t :=
      intervalIntegral.integral_mono_interval hu0.le huu le_rfl
        (Eventually.of_forall hf0) (hf.intervalIntegrable _ _)
    calc
      _ ≤ ∫ t in u..(2 * u), f t / u ^ 2 :=
        intervalIntegral.integral_mono_on huu (hInt hu0 huu)
          ((hf.div_const _).intervalIntegrable _ _) hpt
      _ = (∫ t in u..(2 * u), f t) / u ^ 2 := intervalIntegral.integral_div _ _
      _ ≤ (C * (2 * u)) / u ^ 2 :=
        div_le_div_of_nonneg_right (hseg.trans (hm _ huY)) (sq_nonneg u)
      _ = _ := by field_simp
  let U (n : ℕ) : ℝ := 2 ^ n * Y
  have hU (n : ℕ) : Y ≤ U n := by
    exact le_mul_of_one_le_left hY.le (one_le_pow₀ (by norm_num) : 1 ≤ (2 : ℝ) ^ n)
  have hUn (n : ℕ) : U (n + 1) = 2 * U n := by simp [U, pow_succ, mul_assoc, mul_left_comm]
  have hBound (n : ℕ) :
      ∫ t in Y..(U n), f t / t ^ 2 ≤ 4 * C / Y - 4 * C / U n := by
    induction n with
    | zero => simp [U]
    | succ n ih =>
      rw [hUn]
      have hu : 0 < U n := hY.trans_le (hU n)
      have huu : U n ≤ 2 * U n := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hInt hY (hU n)) (hInt hu huu)]
      calc
        _ ≤ (4 * C / Y - 4 * C / U n) + 2 * C / U n := add_le_add ih (hStep _ (hU n))
        _ = _ := by field_simp; ring
  have hUlim : Tendsto U atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hY).2
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hAll (n : ℕ) : ∫ t in Y..(U n), f t / t ^ 2 ≤ 4 * C / Y :=
    (hBound n).trans (sub_le_self _ (by positivity))
  have hi : IntegrableOn (fun t => f t / t ^ 2) (Ioi Y) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (4 * C / Y) Y
      (fun n => (hInt hY (hU n)).1) hUlim (Eventually.of_forall fun n => by
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (hf0 _) (sq_nonneg _))] using hAll n)
  exact ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi Y hi hUlim)
    (Eventually.of_forall hAll)⟩

/-- LEAF: the high frequency tail bound above height Y: the squared Dirichlet polynomial
weighted by the inverse square frequency is bounded by the sieve modulus squared times the
logarithmic saving, over the two regions t >= Y and t <= -Y. -/
theorem leaf_518_high_frequency_tail_k7q2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let G : ℂ → ℂ := fun s =>
        ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
      (∫ t in Set.Ici Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) +
        (∫ t in Set.Iic (-Y), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2 ∂volume) ≤
        C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y := by
  intro A hA
  let B := |v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3)
  let M := 2 * (2 + 12 * Real.pi) * B ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp
    (S64LowExcCharNP.sieveQ_eventually_ge_log_power_mul
      (ε := ε) (by linarith) A (4 * M))
  refine ⟨max C 4, ?_⟩
  intro x hx q hq hqQ
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  let Y := x ^ (11 / 20 + ε)
  let S := rightInterval ε x
  let b := upperNormCoeff ε (fun x m => v / D x m)
  let G := route1129G ε b x q
  let H := fun t : ℝ => ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ Y := upper_Y_ge_two hε hx4
  have hY1 : 1 ≤ Y := by linarith
  let a := fun m : ℕ => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
    (m : ℂ) ^ (1 / 2 : ℂ)
  have hmBounds (m : ℕ) (hm : m ∈ S) : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    have hh := Finset.mem_Ioc.mp hm
    exact ⟨Nat.lt_of_floor_lt hh.1,
      (Nat.cast_le.mpr hh.2).trans (Nat.floor_le (by positivity))⟩
  have hm1 (m : ℕ) (hm : m ∈ S) : 1 ≤ m := by
    have hh := Finset.mem_Ioc.mp hm
    omega
  have hCard : (S.card : ℝ) ≤ 2 * Y := by
    have hcardNat : S.card ≤ ⌊2 * Y⌋₊ := by
      change (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card ≤ ⌊2 * Y⌋₊
      simp [Nat.card_Ioc]
    exact (Nat.cast_le.mpr hcardNat).trans (Nat.floor_le (by positivity))
  have hA2 (m : ℕ) (hm : m ∈ S) : ‖a m‖ ^ 2 ≤ B ^ 2 / Y := by
    obtain ⟨hmY, hm2Y⟩ := hmBounds m hm
    have hm0 : 0 < (m : ℝ) := hY.trans hmY
    have hmne : m ≠ 0 := by have := hm1 m hm; omega
    have hraw := upper_raw_abs_le hε8 hY2 hmne hm2Y
    have hd : 0 < D x m := hc.trans_le (hDc x m)
    have hscale : |v / D x m| ≤ |v| / c := by
      rw [abs_div, abs_of_pos hd]
      exact div_le_div_of_nonneg_left (abs_nonneg v) hc (hDc x m)
    have hb : |b x m| ≤ B := by
      change |upperNormCoeff ε (fun x m => v / D x m) x m| ≤ B
      rw [upperNormCoeff, if_pos (show 2 ≤ Y ∧ m ∈ S from ⟨hY2, hm⟩), abs_mul]
      exact mul_le_mul hscale hraw (abs_nonneg _) (by positivity)
    have hmhalf : ‖(m : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (m : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm0, Real.sqrt_eq_rpow]
      norm_num
    have hχ := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) (m : ZMod q)
    have hcoef : ‖(b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤ B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul hb hχ (norm_nonneg _) hB
    dsimp only [a]
    rw [norm_div, hmhalf, div_pow, Real.sq_sqrt hm0.le]
    calc
      _ ≤ B ^ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcoef 2) hm0.le
      _ ≤ B ^ 2 / Y := div_le_div_of_nonneg_left (sq_nonneg B) hY hmY.le
  have hG (t : ℝ) :
      G ((1 / 2 : ℂ) + (t : ℂ) * I) = ∑ m ∈ S, a m * (m : ℂ) ^ (-((t : ℂ) * I)) := by
    change (∑ m ∈ S, (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = _
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by have := hm1 m hm; omega : m ≠ 0)
    dsimp only [a]
    rw [Complex.cpow_add _ _ hm0, Complex.cpow_neg, div_mul_eq_div_div]
    rfl
  have hH : Continuous H :=
    (route1129_523G_half_line_continuous ε b x q).norm.pow 2
  have hH0 (t : ℝ) : 0 ≤ H t := by dsimp [H]; positivity
  have hHm (T : ℝ) (hT : Y ≤ T) : ∫ t in (-T)..T, H t ≤ M * T := by
    have hT0 : 0 ≤ T := hY.le.trans hT
    have hmean := Task795.dirichlet_mean_value_error S a T hm1
    have hmean' := (le_abs_self _).trans hmean
    simp_rw [← hG] at hmean'
    have hterm (m : ℕ) (hm : m ∈ S) :
        (2 * T + 6 * Real.pi * (m : ℝ)) * ‖a m‖ ^ 2 ≤
          (2 + 12 * Real.pi) * T * (B ^ 2 / Y) := by
      have hm2T : (m : ℝ) ≤ 2 * T := (hmBounds m hm).2.trans (by linarith)
      have hpi := mul_le_mul_of_nonneg_left hm2T (show 0 ≤ 6 * Real.pi by positivity)
      exact mul_le_mul (by linarith) (hA2 m hm) (sq_nonneg _) (by positivity)
    have hsum : ∑ m ∈ S, (2 * T + 6 * Real.pi * (m : ℝ)) * ‖a m‖ ^ 2 ≤ M * T := by
      calc
        _ ≤ ∑ _m ∈ S, (2 + 12 * Real.pi) * T * (B ^ 2 / Y) :=
          Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * ((2 + 12 * Real.pi) * T * (B ^ 2 / Y)) := by simp
        _ ≤ (2 * Y) * ((2 + 12 * Real.pi) * T * (B ^ 2 / Y)) :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = M * T := by dsimp [M]; field_simp
    have hsum' :
        ∑ m ∈ S, (2 * T + 6 * Real.pi * (m : ℝ)) * ‖a m‖ ^ 2 =
          2 * T * (∑ m ∈ S, ‖a m‖ ^ 2) +
            6 * Real.pi * ∑ m ∈ S, (m : ℝ) * ‖a m‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hsum'] at hsum
    dsimp [H]
    linarith
  let F := fun t : ℝ => H t + H (-t)
  have hF : Continuous F := hH.add (hH.comp continuous_neg)
  have hF0 (t : ℝ) : 0 ≤ F t := add_nonneg (hH0 t) (hH0 (-t))
  have hFm (T : ℝ) (hT : Y ≤ T) : ∫ t in 0..T, F t ≤ M * T := by
    dsimp [F]
    have hNeg : IntervalIntegrable (fun t : ℝ => H (-t)) volume 0 T :=
      (hH.comp continuous_neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hH.intervalIntegrable 0 T) hNeg,
      intervalIntegral.integral_comp_neg, neg_zero, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _)
        (hH.intervalIntegrable _ _)]
    exact hHm T hT
  obtain ⟨hIF, ht⟩ := p04_518_dyadic_tail_task976 F hF hF0 hY hM hFm
  have hInt (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
      (hgF : ∀ t, g t ≤ F t) : IntegrableOn (fun t => g t / t ^ 2) (Set.Ioi Y) := by
    refine Integrable.mono' hIF (hg.measurable.div (continuous_pow 2).measurable).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hg0 t) (sq_nonneg t))]
    exact div_le_div_of_nonneg_right (hgF t) (sq_nonneg t)
  have hIpos := hInt H hH hH0 (fun t => le_add_of_nonneg_right (hH0 (-t)))
  have hIneg := hInt (fun t => H (-t)) (hH.comp continuous_neg) (fun t => hH0 (-t))
    (fun t => le_add_of_nonneg_left (hH0 t))
  have hsum (t : ℝ) : F t / t ^ 2 = H t / t ^ 2 + H (-t) / t ^ 2 := add_div _ _ _
  change (∫ t in Set.Ici Y, H t / t ^ 2) + (∫ t in Set.Iic (-Y), H t / t ^ 2) ≤
    max C 4 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) / Y
  rw [integral_Ici_eq_integral_Ioi, ← integral_comp_neg_Ioi]
  simp only [neg_sq]
  rw [← integral_add hIpos hIneg]
  simp only [← hsum]
  refine ht.trans ?_
  have hbudget := hC x ((le_max_left _ _).trans hx)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast (hq.trans hqQ)
  have hP : (sieveQ ε x : ℝ) ≤ (q : ℝ) * sieveQ ε x :=
    le_mul_of_one_le_left (by positivity) hq1
  have hP1 : 1 ≤ (q : ℝ) * sieveQ ε x := hQ1.trans hP
  have hP2 : (sieveQ ε x : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := hP.trans (by
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) * sieveQ ε x by positivity)
      (sub_nonneg.mpr hP1)])
  have hLog : 0 < Real.log x := Real.log_pos (by linarith)
  have hLogMul : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
    rw [← Real.rpow_add hLog, add_neg_cancel, Real.rpow_zero]
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLog.le _
  have hsmall : 4 * M ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
    calc
      _ = (4 * M * Real.log x ^ A) * Real.log x ^ (-A) := by
        rw [mul_assoc, hLogMul, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbudget.trans hP2) hL
  have hdivide := div_le_div_of_nonneg_right hsmall hY.le
  refine hdivide.trans ?_
  have hCX : 1 ≤ max C 4 := by linarith [le_max_right C (4 : ℝ)]
  apply div_le_div_of_nonneg_right _ hY.le
  have hm := mul_le_mul_of_nonneg_right hCX
    (show 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) by positivity)
  simpa only [one_mul, mul_assoc] using hm

/-- The scalar bookkeeping identity combining the Plancherel factor with the two
frequency estimates. -/
private lemma p04_518_scalar_identity_k7q2 (Y P T2 Lx c2 c4 : ℝ)
    (hY : 0 < Y) (hP : 0 < P) (hT2 : T2 = Y / P) :
    (9 * Y ^ 2 / (2 * Real.pi)) *
      (36 * (c2 * (Y / T2 ^ 2) * Lx) +
       16 * (c4 * (P ^ 2 * Lx / Y))) =
    ((9 / (2 * Real.pi)) * (36 * c2 + 16 * c4)) * P ^ 2 * Y * Lx := by
  subst hT2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hY.ne', hP.ne', hpi]

private theorem p04_principal_518_of_weighted_task976
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (h52 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T₂ := Y / ((q : ℝ) * sieveQ ε x)
      let G := route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
      (∫ t in (-Y)..(-T₀), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) +
        (∫ t in T₀..Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤
        C * (Y / T₂ ^ 2) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C3, h3⟩ := h52 A hA
  obtain ⟨C4, h4⟩ := leaf_518_high_frequency_tail_k7q2 hε hε8 v hc hDc hDLip A hA
  let C0 : ℝ := (9 / (2 * Real.pi)) * (36 * |C3| + 16 * |C4|)
  let Ctot : ℝ := max (max C0 (max C3 C4)) (Real.exp 8)
  refine ⟨Ctot, ?_⟩
  intro x hx q hq hqQ z hz1 hz2
  dsimp only
  have hxC0 : C0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC34 : max C3 C4 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxC3 : C3 ≤ x := le_trans (le_max_left C3 C4) hxC34
  have hxC4 : C4 ≤ x := le_trans (le_max_right C3 C4) hxC34
  have hxexp : Real.exp 8 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.exp 8 :=
      le_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))
    exact le_trans h1 hxexp
  have hx0 : 0 < x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    exact Real.one_le_rpow hx1 (by linarith [hε])
  have hY0 : 0 ≤ Y := hYpos.le
  have hL8 : 8 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 8) hxexp
  have hL0 : 0 ≤ Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  set T0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hT0def
  have hT0Y : T0 ≤ Y := by
    have h13 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hsqrt_eq : Real.log x ^ (1 / 2 : ℝ) = Real.sqrt (Real.log x) := by
      rw [Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hhalf : Real.log x / 2 ≤ (11 / 20 + ε) * Real.log x := by
      nlinarith
    have hpowle : Real.log x ^ (1 / 3 : ℝ) ≤ (11 / 20 + ε) * Real.log x := by
      rw [← hsqrt_eq] at hsqrt_le
      linarith
    have hYexp : Y = Real.exp (Real.log x * (11 / 20 + ε)) := by
      rw [hYdef, Real.rpow_def_of_pos hx0]
    calc T0 = Real.exp (Real.log x ^ (1 / 3 : ℝ)) := rfl
      _ ≤ Real.exp ((11 / 20 + ε) * Real.log x) := Real.exp_le_exp.mpr hpowle
      _ = Real.exp (Real.log x * (11 / 20 + ε)) := by rw [mul_comm]
      _ = Y := hYexp.symm
  set P : ℝ := (q : ℝ) * (sieveQ ε x : ℝ) with hPdef
  have hQge1 : 1 ≤ sieveQ ε x := le_trans hq hqQ
  have hQposNat : 0 < sieveQ ε x := lt_of_lt_of_le (by norm_num) hQge1
  have hqposNat : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hPpos : 0 < P := by
    rw [hPdef]
    exact mul_pos (by exact_mod_cast hqposNat) (by exact_mod_cast hQposNat)
  set T2 : ℝ := Y / P with hT2def
  have hT2pos : 0 < T2 := div_pos hYpos hPpos
  have hQle : (sieveQ ε x : ℝ) ≤ Y ^ (1 / 16 : ℝ) := by
    simpa [hYdef] using
      LeanLab.BHP1997.S64LowExcCharNP.sieveQ_le_sixteenth (ε := ε) (x := x) hY1
  have hPle : P ≤ Y ^ (1 / 8 : ℝ) := by
    have hqle : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
    have hQ0 : (0 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQposNat.le
    have hqq : P ≤ (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) := by
      rw [hPdef]
      exact mul_le_mul_of_nonneg_right hqle hQ0
    have hQ2 : (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) ≤
        Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) :=
      mul_le_mul hQle hQle hQ0 (Real.rpow_nonneg hY0 _)
    have hpow : Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) = Y ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    exact hqq.trans (hQ2.trans_eq hpow)
  have hT2ge1 : 1 ≤ T2 := by
    rw [hT2def]
    have hYq : Y ^ (1 / 8 : ℝ) ≤ Y := by
      calc Y ^ (1 / 8 : ℝ) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = Y := Real.rpow_one Y
    simpa using (le_div_iff₀ hPpos).mpr (by simpa using hPle.trans hYq)
  have hz0 : 0 < z := by
    have hfrac : 0 < P / (6 * Y) := div_pos hPpos (by positivity)
    have hz1' : P / (6 * Y) ≤ z := by
      rw [hPdef]
      simpa [hYdef] using hz1
    exact lt_of_lt_of_le hfrac hz1'
  have hzT2 : z ≤ 6 / T2 := by
    have hz2' : z ≤ 6 * P / Y := by
      rw [hPdef]
      simpa [hYdef, mul_assoc] using hz2
    have hcalc : 6 / T2 = 6 * P / Y := by
      rw [hT2def]
      field_simp [hYpos.ne', hPpos.ne']
    rwa [hcalc]
  have hB := leaf_518_plancherel_bound_k7q2 (ε := ε) hε (q := q) hq
    (lam := fun x m => v / D x m) (x := x) (z := z) (T2 := T2)
    hx1 hz0 hzT2 hT2ge1 hT0Y
  have hC := h3 x hxC3 q hq hqQ
  have hD := h4 x hxC4 q hq hqQ
  dsimp only at hB hC hD
  rw [← hYdef, ← hT0def] at hB
  rw [← hYdef, ← hT0def, ← hPdef, ← hT2def] at hC
  rw [← hYdef, ← hPdef] at hD
  constructor
  · have hInt := leaf_518_window_difference_integrable_k7q2 (ε := ε) hε (q := q) hq
      (lam := fun x m => v / D x m) x hx1 z hz0
    dsimp only at hInt
    simpa only [hYdef] using hInt
  · let Wint : ℝ := (∫ t in (-Y)..(-T0),
        ‖(∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 / (T2 ^ 2 + t ^ 2)) +
      (∫ t in T0..Y,
        ‖(∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 / (T2 ^ 2 + t ^ 2))
    let Tail : ℝ := (∫ t in Set.Ici Y,
        ‖(∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 / t ^ 2 ∂volume) +
      (∫ t in Set.Iic (-Y),
        ‖(∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 / t ^ 2 ∂volume)
    have hC' : Wint ≤ |C3| * (Y / T2 ^ 2) * Real.log x ^ (-A) := by
      have hy0 : 0 ≤ Y / T2 ^ 2 := div_nonneg hY0 (sq_nonneg _)
      have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C3) hy0) hLA
      exact le_trans hC hmul
    have hD' : Tail ≤ |C4| * (P ^ 2 * Real.log x ^ (-A) / Y) := by
      have hnon : 0 ≤ P ^ 2 * Real.log x ^ (-A) / Y :=
        div_nonneg (mul_nonneg (sq_nonneg P) (Real.rpow_nonneg hL0 _)) hY0
      have hcalc : C4 * P ^ 2 * Real.log x ^ (-A) / Y =
          C4 * (P ^ 2 * Real.log x ^ (-A) / Y) := by ring
      rw [hcalc] at hD
      exact le_trans hD (mul_le_mul_of_nonneg_right (le_abs_self C4) hnon)
    have hR : 36 * Wint + 16 * Tail ≤
        36 * (|C3| * (Y / T2 ^ 2) * Real.log x ^ (-A)) +
          16 * (|C4| * (P ^ 2 * Real.log x ^ (-A) / Y)) := by
      have h36 := mul_le_mul_of_nonneg_left hC' (by norm_num : (0 : ℝ) ≤ 36)
      have h16 := mul_le_mul_of_nonneg_left hD' (by norm_num : (0 : ℝ) ≤ 16)
      linarith
    have hfactor : 0 ≤ 9 * Y ^ 2 / (2 * Real.pi) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hstep : (9 * Y ^ 2 / (2 * Real.pi)) * (36 * Wint + 16 * Tail) ≤
        C0 * P ^ 2 * Y * Real.log x ^ (-A) := by
      calc
        (9 * Y ^ 2 / (2 * Real.pi)) * (36 * Wint + 16 * Tail)
            ≤ (9 * Y ^ 2 / (2 * Real.pi)) *
                (36 * (|C3| * (Y / T2 ^ 2) * Real.log x ^ (-A)) +
                  16 * (|C4| * (P ^ 2 * Real.log x ^ (-A) / Y))) :=
              mul_le_mul_of_nonneg_left hR hfactor
        _ = C0 * P ^ 2 * Y * Real.log x ^ (-A) :=
              p04_518_scalar_identity_k7q2 Y P T2 (Real.log x ^ (-A)) |C3| |C4|
                hYpos hPpos hT2def
    have hC0le : C0 ≤ Ctot :=
      le_trans (le_max_left C0 (max C3 C4)) (le_max_left _ _)
    have hnonneg : 0 ≤ P ^ 2 * Y * Real.log x ^ (-A) :=
      mul_nonneg (mul_nonneg (sq_nonneg P) hY0) (Real.rpow_nonneg hL0 _)
    have hfinal : C0 * P ^ 2 * Y * Real.log x ^ (-A) ≤
        Ctot * P ^ 2 * Y * Real.log x ^ (-A) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hC0le hnonneg
    refine le_trans hB ?_
    exact le_trans hstep (by simpa only [hYdef] using hfinal)

/-- Assembly: the sealed statement follows from the four leaves above. -/
theorem p04_principal_518_k922_split
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact p04_principal_518_of_weighted_task976 hε hε8 v hc hDc hDLip
    (leaf_518_display52_weighted_k7q2 hε hε8 v hc hDc hDLip)

/-- P0069 page 43 display 5.2. CONDITIONAL on the weighted moment at modulus one.
The principal polynomial for the upper weight is independent of the allowed modulus,
and increasing the modulus multiplies the kernel bound by at most the square of q. -/
theorem p04_principal_display52_of_modulus_one_task976
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) (D : ℝ → ℕ → ℝ)
    (hOne : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      1 ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T₂ := Y / (sieveQ ε x : ℝ)
      let G := route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x 1
      (∫ t in (-Y)..(-T₀), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) +
        (∫ t in T₀..Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤
        C * (Y / T₂ ^ 2) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T₂ := Y / ((q : ℝ) * sieveQ ε x)
      let G := route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
      (∫ t in (-Y)..(-T₀), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) +
        (∫ t in T₀..Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤
        C * (Y / T₂ ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := hOne A hA
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (Decomp386c.eventually_low_height_le_power (α := 11 / 20 + ε) (by linarith))
  refine ⟨max C (max M 1), ?_⟩
  intro x hx q hq hqQ
  have hx1 : 1 ≤ x := (le_max_right M 1).trans ((le_max_right _ _).trans hx)
  let Y := x ^ (11 / 20 + ε)
  let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let Q := (sieveQ ε x : ℝ)
  let p := (q : ℝ)
  let T := Y / (p * Q)
  let V := Y / Q
  let b := upperNormCoeff ε (fun x m => v / D x m)
  let s := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I
  let g := fun t : ℝ => ‖route1129G ε b x 1 (s t)‖ ^ 2
  let gq := fun t : ℝ => ‖route1129G ε b x q (s t)‖ ^ 2
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hp1 : 1 ≤ p := by dsimp [p]; exact_mod_cast hq
  have hp : 0 < p := by linarith
  have hq₁ : 1 ≤ sieveQ ε x := hq.trans hqQ
  have hQ : 0 < Q := by
    dsimp [Q]
    exact_mod_cast (show 0 < sieveQ ε x by omega)
  have hT : 0 < T := div_pos hY (mul_pos hp hQ)
  have hV : 0 < V := div_pos hY hQ
  have hHeight : T₀ ≤ Y := hM x ((le_max_left M 1).trans ((le_max_right _ _).trans hx))
  have hVeq : V = p * T := by dsimp [V, T]; field_simp
  have hp₂ : 1 ≤ p ^ 2 := one_le_pow₀ hp1
  have hgEq : gq = g := by
    funext t
    dsimp [gq, g, route1129G]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [b]
    rw [upper_normalized_principal_eq hε hε8 hq hqQ,
      upper_normalized_principal_eq hε hε8 (q := 1) (by norm_num) hq₁]
  have hg : Continuous g := (route1129_523G_half_line_continuous ε b x 1).norm.pow 2
  have hfT : Continuous (fun t : ℝ => g t / (T ^ 2 + t ^ 2)) :=
    hg.div (continuous_const.add (continuous_pow 2)) (fun t => (by positivity : 0 < T ^ 2 + t ^ 2).ne')
  have hfV : Continuous (fun t : ℝ => g t / (V ^ 2 + t ^ 2)) :=
    hg.div (continuous_const.add (continuous_pow 2)) (fun t => (by positivity : 0 < V ^ 2 + t ^ 2).ne')
  have hpt (t : ℝ) : g t / (T ^ 2 + t ^ 2) ≤ p ^ 2 * (g t / (V ^ 2 + t ^ 2)) := by
    have ht := le_mul_of_one_le_left (sq_nonneg t) hp₂
    have hd : V ^ 2 + t ^ 2 ≤ p ^ 2 * (T ^ 2 + t ^ 2) := by
      rw [hVeq]
      nlinarith
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hd (show 0 ≤ g t by dsimp [g]; positivity)
  have hBand (a d : ℝ) (had : a ≤ d) :
      ∫ t in a..d, g t / (T ^ 2 + t ^ 2) ≤ p ^ 2 * ∫ t in a..d, g t / (V ^ 2 + t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on had (hfT.intervalIntegrable a d)
      ((continuous_const.mul hfV).intervalIntegrable a d) (fun t _ => hpt t)
  change (∫ t in (-Y)..(-T₀), gq t / (T ^ 2 + t ^ 2)) +
    (∫ t in T₀..Y, gq t / (T ^ 2 + t ^ 2)) ≤
    max C (max M 1) * (Y / T ^ 2) * Real.log x ^ (-A)
  rw [hgEq]
  have hOne' := hC x ((le_max_left _ _).trans hx) hq₁
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  calc
    _ ≤ p ^ 2 * ((∫ t in (-Y)..(-T₀), g t / (V ^ 2 + t ^ 2)) +
          (∫ t in T₀..Y, g t / (V ^ 2 + t ^ 2))) := by
        rw [mul_add]
        exact add_le_add (hBand _ _ (neg_le_neg hHeight)) (hBand _ _ hHeight)
    _ ≤ p ^ 2 * (C * (Y / V ^ 2) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_left hOne' (sq_nonneg p)
    _ = C * (Y / T ^ 2) * Real.log x ^ (-A) := by
      rw [hVeq]
      field_simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hL

/-- P0069 pages 43 and 52, Lemma 29 and display 5.18 for the normalized upper weight of page 53.
CONDITIONAL on the weighted principal moment in display 5.2 at modulus one. -/
theorem p04_principal_518_of_modulus_one_task976
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hOne : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      1 ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T₂ := Y / (sieveQ ε x : ℝ)
      let G := route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x 1
      (∫ t in (-Y)..(-T₀), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) +
        (∫ t in T₀..Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤
        C * (Y / T₂ ^ 2) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact p04_principal_518_of_weighted_task976 hε hε8 v hc hDc hDLip
    (p04_principal_display52_of_modulus_one_task976 hε hε8 v D hOne)

end LeanLab.BHP1997.DecompC165d
