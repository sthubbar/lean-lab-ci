/-
Split the first upper-window half from the full upper-window estimate. One leaf restricts a
nonnegative integral to the subinterval and the other relaxes the multiplicative constant.
At `x = 1` the logarithm is zero; zero, one, and negative constants still satisfy `C₀ ≤ max C₀ 1`.
At `z = 0` the windows have zero width, and empty filters give zero sums. The interval leaf only
needs `0 ≤ z`, so those cases are not excluded. All divisions here are real divisions.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

private theorem f8732pf_window_sum_measurable
    (b : ℝ → ℕ → ℝ) (ε x : ℝ) (q : ℕ) (z : ℝ) :
    Measurable (fun y : ℝ =>
      ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) := by
  have h : (fun y : ℝ =>
      ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      = fun y : ℝ => ∑ m ∈ rightInterval ε x,
        if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) else 0 := by
    funext y
    rw [Finset.sum_filter]
  rw [h]
  refine Finset.measurable_sum _ fun m _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le (f := fun y : ℝ => y) (g := fun _ : ℝ => (m : ℝ))
      measurable_id measurable_const).inter
    (measurableSet_le (f := fun _ : ℝ => (m : ℝ)) (g := fun y : ℝ => y + y * z)
      measurable_const (by fun_prop))

private theorem f8732pf_window_integrable
    (b : ℝ → ℕ → ℝ) (ε x : ℝ) (hx : 1 ≤ x) (q : ℕ) (z : ℝ) (hz : 0 ≤ z)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    IntervalIntegrable (fun y =>
      ‖(∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε b x q y z‖ ^ 2) volume a c := by
  set S : ℝ → ℂ := fun y =>
    ∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) with hS
  have hSm : Measurable S := f8732pf_window_sum_measurable b ε x q z
  have hWcont : ContinuousOn (fun y : ℝ => route1129W ε b x q y z) (Set.Ioi 0) :=
    (route1129_523_continuity ε b x q hz).1
  have hsub : Set.Icc a c ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hWcont.mono hsub)
  set B : ℝ := ∑ m ∈ rightInterval ε x,
    ‖(b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)‖ with hB
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK a ⟨le_rfl, hac⟩)
  have hSb : ∀ y : ℝ, ‖S y‖ ≤ B := fun y =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _)
  have hfm : AEStronglyMeasurable (fun y =>
      ‖S y - route1129W ε b x q y z‖ ^ 2) (volume.restrict (Set.uIoc a c)) := by
    rw [Set.uIoc_of_le hac]
    have hWae : AEStronglyMeasurable (fun y : ℝ => route1129W ε b x q y z)
        (volume.restrict (Set.Ioc a c)) :=
      (hWcont.mono (fun y hy => lt_trans ha hy.1)).aestronglyMeasurable measurableSet_Ioc
    exact ((hSm.aestronglyMeasurable.sub hWae).norm).pow 2
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ => (B + K) ^ 2)
    intervalIntegrable_const hfm ?_
  rw [Set.uIoc_of_le hac]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
  have h1 : ‖S y - route1129W ε b x q y z‖ ≤ B + K := by
    calc ‖S y - route1129W ε b x q y z‖ ≤ ‖S y‖ + ‖route1129W ε b x q y z‖ := norm_sub_le _ _
      _ ≤ B + K := add_le_add (hSb y) (hK y ⟨hy.1.le, hy.2⟩)
  simp only [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2


/-- LEAF: Restrict the nonnegative squared-error integral on the whole upper window to its
first half, using positivity of the integrand and the ordering of the three endpoints. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(9 * x ^ (11 / 20 + ε) / 4),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
      ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hab : 3 * x ^ (11 / 20 + ε) / 2 ≤ 9 * x ^ (11 / 20 + ε) / 4 := by linarith
  have hbc : 9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  have hac : 3 * x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  have hint : IntervalIntegrable (fun y =>
      ‖(∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2)
      volume (3 * x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) :=
    f8732pf_window_integrable (fun x m => upperNormCoeff ε (fun x m => v / D x m) x m)
      ε x hx q z hz (by linarith [hY]) hac
  exact intervalIntegral.integral_mono_interval (le_rfl) hab hbc
    (Filter.Eventually.of_forall (fun y => sq_nonneg _)) hint

/-- LEAF: Relax the full-window constant to its maximum with one; at `x ≥ 1` the squared,
power, and negative-logarithm factors multiplying that constant are all nonnegative. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax
    (C₀ A ε x : ℝ) (hx : 1 ≤ x) (q : ℕ) :
    C₀ * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max C₀ 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hX : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))
      (Real.rpow_nonneg (Real.log_nonneg hx) _)
  calc
    C₀ * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C₀ * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := by ring
    _ ≤ max C₀ 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hX
    _ = max C₀ 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A) := by ring

theorem LEAF_f8732_principal_upper_window_first_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(9 * x ^ (11 / 20 + ε) / 4),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C₀, hC₀⟩ :=
    LEAF_f8732_principal_upper_window h4 h9 hε hε8 v hc hDc hDLip A hA
  refine ⟨max C₀ 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right C₀ 1) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hz0 : 0 ≤ z := le_trans (by positivity) hzlo
  calc
    _ ≤ ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 :=
      LEAF_f8732_principal_upper_window_first_interval_mono (D := D) v x hx1 q z hz0
    _ ≤ C₀ * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      hC₀ x (le_trans (le_max_left C₀ 1) hx) q hq hqQ z hzlo hzhi
    _ ≤ max C₀ 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      LEAF_f8732_principal_upper_window_first_constant_relax C₀ A ε x hx1 q

end LeanLab.BHP1997.DecompF8732
