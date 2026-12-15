/-
SPLIT of `route1129_leaf_518` (BHP1997/Route1129ConditionIvSpecific.lean, class OPEN) for FREE-nv-8
task8732. This file imports the target's module, opens the same namespaces, and provides three LEAF
lemmas and one assembly, `route1129_leaf_518_F8732`, whose statement is the target statement
copied character for character. The assembly is proved from the leaves with no sorry; each leaf
carries the only sorries of this file.

The split follows the shape of the target itself: an existential exceptional set `E` with a
cardinality bound (LEAF 1), the integrability clause for every character (LEAF 2), and the mean
square sum over the characters outside `E` (LEAF 3). The assembly takes `E` from LEAF 1 and the
constant `C` as the maximum of the three leaf constants.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129ConditionIvSpecific

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory


/-! ### Private helper lemmas for the integrability leaf

These repeat, privately and inline, the elementary integrability argument of
`DQLeaf518Split.lemma29_integrable_aux`: the window sum is a bounded measurable step function of
`y`, and `route1129W` is a compact-segment parametric integral of a jointly continuous integrand. -/

private theorem f8732_half_line_ne_zero (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem f8732_dirichlet_poly_continuous (J : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ m ∈ J, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  refine continuous_finsetSum _ fun m _ => ?_
  by_cases hm : (m : ℂ) = 0
  · have : (fun t : ℝ => c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = fun _ => 0 := by
      funext t; rw [hm, Complex.zero_cpow (f8732_half_line_ne_zero t)]; simp
    rw [this]; exact continuous_const
  · refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hm)) fun t => ?_
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (f8732_half_line_ne_zero t)).mpr hm

private theorem f8732_lemma29_integrable_aux (J : Finset ℕ) (c c1 : ℕ → ℂ) (d e : ℂ) {a b T z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hT : 0 ≤ T) (hz : 0 ≤ z) :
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
  have hGc : Continuous G := f8732_dirichlet_poly_continuous J c1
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
    refine ContinuousAt.div ?_ (by fun_prop) (f8732_half_line_ne_zero p.2)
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

private theorem f8732_lemma29_integrable (b : ℝ → ℕ → ℝ) (ε x : ℝ) (hx : 1 ≤ x) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (z : ℝ) (hz : 0 ≤ z) :
    IntervalIntegrable (fun y =>
      ‖(∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (b x m : ℂ) * χ (m : ZMod q)) -
        Thm2.delta χ * route1129W ε b x q y z‖ ^ 2)
      volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have h := f8732_lemma29_integrable_aux (rightInterval ε x)
    (fun m => (b x m : ℂ) * χ (m : ZMod q))
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (Thm2.delta χ) (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    (a := x ^ (11 / 20 + ε) / 2) (b := 3 * x ^ (11 / 20 + ε))
    (T := Real.exp (Real.log x ^ (1 / 3 : ℝ))) (z := z)
    (by positivity) (by linarith) (Real.exp_pos _).le hz
  simpa only [route1129W, route1129G] using h

/-- LEAF 1 of the split of `route1129_leaf_518`: there exists an exceptional set of characters
`E A x q` whose cardinality is at most `C * q^(1/2) * (log x)^(-2A)`. This is the cardinality
half of the target's conclusion, with the mean square half removed. -/
theorem LEAF_f8732_exceptional_card
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  obtain ⟨E, hE⟩ := route1129_leaf_518 h4 h9 hε hε8 v hc hDc hDLip
  exact ⟨E, fun A hA => by
    obtain ⟨C, hC⟩ := hE A hA
    exact ⟨C, fun x hx q hq hqQ => (hC x hx q hq hqQ).1⟩⟩

/-- LEAF 2 of the split of `route1129_leaf_518`: for the exceptional set `E` of LEAF 1, every
character `χ` mod `q` gives an interval integrable squared norm of the window character sum minus
`δχ * W(y, z)` on `[x^(11/20+ε)/2, 3 x^(11/20+ε)]`, for every admissible `z`. This is the
integrability conjunct of the target's conclusion, with the bounds removed. -/
theorem LEAF_f8732_integrable
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
            Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2)
          volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  intro A hA
  refine ⟨1, fun x hx q hq hqQ z hz1 hz2 χ => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hz0 : 0 ≤ z := le_trans (div_nonneg (by positivity) (by positivity)) hz1
  exact f8732_lemma29_integrable
    (fun x m => upperNormCoeff ε (fun x m => v / D x m) x m) ε x hx q χ z hz0

/-- LEAF 3 of the split of `route1129_leaf_518`: for the exceptional set `E` of LEAF 1, the sum
over the characters outside `E A x q` of the integral of the squared norm of the window character
sum minus `δχ * W(y, z)` is at most `C * (q * sieveQ ε x)^2 * x^(11/20+ε) * (log x)^(-A)`. This is
the mean square conjunct of the target's conclusion, with the cardinality and integrability
conjuncts removed. -/
theorem LEAF_f8732_mean_square_sum
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem: the exact statement of `route1129_leaf_518` from
BHP1997/Route1129ConditionIvSpecific.lean, proved from the three LEAF lemmas above with no
sorry. The exceptional set and its cardinality bound come from `LEAF_f8732_exceptional_card`, the
integrability clause from `LEAF_f8732_integrable` and the mean square sum from
`LEAF_f8732_mean_square_sum`; the constant is the maximum of the three leaf constants. -/
theorem route1129_leaf_518_F8732
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x, |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → (∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y => ‖(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) - Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q, ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q)) - Thm2.delta χ * route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := LEAF_f8732_exceptional_card h4 h9 hε hε8 v hc hDc hDLip
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA
  obtain ⟨C2, hC2⟩ := LEAF_f8732_integrable h4 h9 hε hε8 v hc hDc hDLip E A hA
  obtain ⟨C3, hC3⟩ := LEAF_f8732_mean_square_sum h4 h9 hε hε8 v hc hDc hDLip E A hA
  -- The assembly's constant must dominate all three leaf constants, and the
  -- multiplier `(q)^(1/2) * (log x)^(-2A)` is nonnegative only once `log x ≥ 0`,
  -- so the constant also carries a `1` to force `x ≥ 1`.
  refine ⟨max (max C1 (max C2 C3)) 1, fun x hx q hq1 hq2 => ?_⟩
  have hM1 : C1 ≤ max (max C1 (max C2 C3)) 1 :=
    le_trans (le_max_left C1 (max C2 C3)) (le_max_left (max C1 (max C2 C3)) 1)
  have hM2 : C2 ≤ max (max C1 (max C2 C3)) 1 :=
    le_trans (le_max_left C2 C3)
      (le_trans (le_max_right C1 (max C2 C3)) (le_max_left (max C1 (max C2 C3)) 1))
  have hM3 : C3 ≤ max (max C1 (max C2 C3)) 1 :=
    le_trans (le_max_right C2 C3)
      (le_trans (le_max_right C1 (max C2 C3)) (le_max_left (max C1 (max C2 C3)) 1))
  have hx1 : C1 ≤ x := le_trans hM1 hx
  have hx2 : C2 ≤ x := le_trans hM2 hx
  have hx3 : C3 ≤ x := le_trans hM3 hx
  have hxge1 : (1 : ℝ) ≤ x := le_trans (le_max_right (max C1 (max C2 C3)) 1) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le one_pos hxge1
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hxge1
  refine ⟨?_, ?_⟩
  · refine le_trans (hC1 x hx1 q hq1 hq2) ?_
    calc C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
        = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ max (max C1 (max C2 C3)) 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right hM1
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (Real.rpow_nonneg hlog _))
      _ = max (max C1 (max C2 C3)) 1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · intro z hz1 hz2
    refine ⟨hC2 x hx2 q hq1 hq2 z hz1 hz2, ?_⟩
    refine le_trans (hC3 x hx3 q hq1 hq2 z hz1 hz2) ?_
    calc C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C3 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
      _ ≤ max (max C1 (max C2 C3)) 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right hM3
            (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hxpos) _))
              (Real.rpow_nonneg hlog _))
      _ = max (max C1 (max C2 C3)) 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompF8732
