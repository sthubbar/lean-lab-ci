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
  sorry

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
  sorry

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
  intro A hA
  obtain ⟨C3, h3⟩ := leaf_518_display52_weighted_k7q2 hε hε8 v hc hDc hDLip A hA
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

end LeanLab.BHP1997.DecompC165d
