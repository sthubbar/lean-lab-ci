/-
Split the squared reference integral on the second upper window into elementary pieces. The
window endpoint leaves record positivity and ordering of the integration limits; the
continuity leaf supplies continuity of the two characteristic functions on the positive
half-line; the pointwise leaf is the squared complex-norm decomposition at each height; and
the assembly integrates the pointwise bound and splits the resulting integral.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_bound

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

private theorem continuous_cpow_line (f : ℝ × ℝ → ℝ) (c : ℂ) (hc : 0 < c.re)
    (hf : Continuous f) :
    Continuous fun p : ℝ × ℝ => (f p : ℂ) ^ (c + (p.2 : ℂ) * I) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : 0 < (c + (p.2 : ℂ) * I).re ∨ f p ≠ 0 := Or.inl (by simpa using hc)
  have hg : ContinuousAt (fun q : ℝ × ℝ => (f q, c + (q.2 : ℂ) * I)) p := by
    apply ContinuousAt.prodMk
    · exact hf.continuousAt
    · fun_prop
  exact (Complex.continuousAt_ofReal_cpow (f p) (c + (p.2 : ℂ) * I) h).comp
    (f := fun q : ℝ × ℝ => (f q, c + (q.2 : ℂ) * I)) (x := p) hg

private theorem continuous_const_line_cpow (a : ℂ) :
    Continuous fun t : ℝ => a ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  by_cases h0 : a = 0
  · subst h0
    have heq : (fun t : ℝ => (0 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = fun _ => 0 := by
      funext t
      have hs : ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
      exact zero_cpow hs
    rw [heq]
    exact continuous_const
  · exact (continuous_const_cpow' h0).comp (by fun_prop)

private theorem continuous_route1129G_line (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) :
    Continuous fun t : ℝ => route1129G ε b x q ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  unfold route1129G
  apply continuous_finset_sum
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    have heq : (fun t : ℝ => (b x 0 : ℂ) * (1 : DirichletCharacter ℂ q) ((0 : ℕ) : ZMod q) /
        ((0 : ℕ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = fun _ => 0 := by
      funext t
      have hs : ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
      have hcp : (((0 : ℕ) : ℂ)) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
        simpa using zero_cpow (x := ((1 / 2 : ℂ) + (t : ℂ) * I)) hs
      rw [hcp]
      simp
    rw [heq]
    exact continuous_const
  · have hne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hs : ∀ t : ℝ, ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro t h
      have := congrArg Complex.re h
      simp at this
    exact continuous_const.div (continuous_const_line_cpow (m : ℂ))
      (fun t => by
        rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero (hs t)]
        exact hne)

private theorem continuous_route1129W_integrand (ε : ℝ) (v : ℝ) (D : ℝ → ℕ → ℝ)
    (x : ℝ) (q : ℕ) (z : ℝ) :
    Continuous (Function.uncurry fun y t : ℝ =>
      route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
          ((1 / 2 : ℂ) + (t : ℂ) * I) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  change Continuous fun p : ℝ × ℝ =>
    route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
        ((1 / 2 : ℂ) + (p.2 : ℂ) * I) *
      ((((p.1 + p.1 * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I) -
        (p.1 : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) / ((1 / 2 : ℂ) + (p.2 : ℂ) * I)
  have hG : Continuous fun p : ℝ × ℝ =>
      route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
        ((1 / 2 : ℂ) + (p.2 : ℂ) * I) :=
    (continuous_route1129G_line ε _ x q).comp continuous_snd
  have hden : Continuous fun p : ℝ × ℝ => ((1 / 2 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  have hden_ne : ∀ p : ℝ × ℝ, ((1 / 2 : ℂ) + (p.2 : ℂ) * I) ≠ 0 := by
    intro p h
    have := congrArg Complex.re h
    simp at this
  have hnum : Continuous fun p : ℝ × ℝ =>
      route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
          ((1 / 2 : ℂ) + (p.2 : ℂ) * I) *
        ((((p.1 + p.1 * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I) -
          (p.1 : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) := by
    apply hG.mul
    apply Continuous.sub
    · exact continuous_cpow_line (fun p : ℝ × ℝ => p.1 + p.1 * z) (1 / 2) (by norm_num)
        (by fun_prop)
    · exact continuous_cpow_line (fun p : ℝ × ℝ => p.1) (1 / 2) (by norm_num)
        continuous_fst
  exact hnum.div hden hden_ne

private theorem continuous_route1129H_integrand (ε : ℝ) (v : ℝ) (D : ℝ → ℕ → ℝ)
    (x : ℝ) (q : ℕ) :
    Continuous (Function.uncurry fun y t : ℝ =>
      route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
          ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  change Continuous fun p : ℝ × ℝ =>
    route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
        ((1 / 2 : ℂ) + (p.2 : ℂ) * I) *
      (p.1 : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)
  have hG : Continuous fun p : ℝ × ℝ =>
      route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
        ((1 / 2 : ℂ) + (p.2 : ℂ) * I) :=
    (continuous_route1129G_line ε _ x q).comp continuous_snd
  have hH : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I) :=
    continuous_cpow_line (fun p : ℝ × ℝ => p.1) (1 / 2) (by norm_num) continuous_fst
  exact hG.mul hH

/-- LEAF: Positivity of the lower endpoint of the second upper window, namely
`9 * x ^ (11 / 20 + ε) / 4 > 0` for `x >= 1`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_window_lower_pos
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) :
    0 < 9 * x ^ (11 / 20 + ε) / 4 := by
  positivity

/-- LEAF: Ordering of the two window endpoints,
`9 * x ^ (11 / 20 + ε) / 4 <= 3 * x ^ (11 / 20 + ε)` for `x >= 1`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_window_endpoint_le
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) :
    9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by
  have hxpos : 0 < x := by linarith
  have hpow : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hxpos.le _
  nlinarith [hpow]

/-- LEAF: Continuity of the two characteristic coefficient functions on the positive
half-line, so their squared norms and linear combinations are interval integrable over the
second upper window. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_route_continuity
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ContinuousOn (fun y : ℝ =>
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z)
      (Set.Ioi (0 : ℝ)) ∧
      ContinuousOn (fun y : ℝ =>
        route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)
      (Set.Ioi (0 : ℝ)) := by
  constructor
  · unfold route1129W
    exact (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (continuous_route1129W_integrand ε v D x q z) _ _)).continuousOn
  · unfold route1129H
    exact (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (continuous_route1129H_integrand ε v D x q) _ _)).continuousOn

/-- LEAF: Pointwise squared-norm decomposition in the complex plane,
`‖A‖ ^ 2 <= 2 * ‖A - B‖ ^ 2 + 2 * ‖B‖ ^ 2` for all complex `A` and `B`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_pointwise_sq_le
    (A B : ℂ) :
    ‖A‖ ^ 2 ≤ 2 * ‖A - B‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have hA : ‖A‖ = ‖(A - B) + B‖ := by rw [sub_add_cancel]
  have h := norm_add_le (A - B) B
  have h1 := norm_nonneg (A - B)
  have h2 := norm_nonneg B
  have hsq : ‖(A - B) + B‖ ^ 2 ≤ (‖A - B‖ + ‖B‖) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul h h (norm_nonneg _) (by linarith)
  rw [hA]
  nlinarith [hsq, sq_nonneg (‖A - B‖ - ‖B‖)]

/-- The second upper-window squared reference integral is bounded by twice the squared
difference integral plus twice the squared reference-term integral, assembled from endpoint
positivity and ordering, continuity on the positive half-line, and the pointwise
squared-norm decomposition. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_split
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
  set a : ℝ := 9 * x ^ (11 / 20 + ε) / 4
  set b : ℝ := 3 * x ^ (11 / 20 + ε)
  have ha0 : 0 < a :=
    LEAF_f8732_principal_upper_window_second_reference_integral_split_window_lower_pos
      (ε := ε) x hx
  have hab : a ≤ b :=
    LEAF_f8732_principal_upper_window_second_reference_integral_split_window_endpoint_le
      (ε := ε) x hx
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact lt_of_lt_of_le ha0 hy.1
  obtain ⟨hWc, hHc⟩ :=
    LEAF_f8732_principal_upper_window_second_reference_integral_split_route_continuity
      (ε := ε) v (D := D) x q z hz
  have hWcont : ContinuousOn (fun y : ℝ => route1129W ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y z) (Set.uIcc a b) :=
    hWc.mono hsub
  have hHcont : ContinuousOn (fun y : ℝ => route1129H ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y) (Set.uIcc a b) :=
    hHc.mono hsub
  have hintW : IntervalIntegrable (fun y : ℝ => ‖route1129W ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) volume a b :=
    ((hWcont.norm).pow 2).intervalIntegrable
  have hintD : IntervalIntegrable (fun y : ℝ => ‖route1129W ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume a b :=
    (((hWcont.sub (continuousOn_const.mul hHcont)).norm).pow 2).intervalIntegrable
  have hintH : IntervalIntegrable (fun y : ℝ => ‖z * route1129H ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) volume a b :=
    (((continuousOn_const.mul hHcont).norm).pow 2).intervalIntegrable
  have hpt : ∀ y : ℝ,
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 +
        2 * ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := by
    intro y
    exact LEAF_f8732_principal_upper_window_second_reference_integral_split_pointwise_sq_le
      (route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z)
      (z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)
  have hintg : IntervalIntegrable (fun y : ℝ =>
      2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 +
      2 * ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume a b := (hintD.const_mul 2).add (hintH.const_mul 2)
  have hmono := intervalIntegral.integral_mono_on hab hintW hintg
    (fun y _ => hpt y)
  have hsplit : ∫ y in a..b,
      (2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 +
        2 * ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) =
      2 * (∫ y in a..b,
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
      2 * (∫ y in a..b,
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
    rw [intervalIntegral.integral_add (hintD.const_mul 2) (hintH.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact hmono.trans_eq hsplit

end LeanLab.BHP1997.DecompF8732
