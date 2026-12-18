/-
Split the second upper-window reference term into the window integral of `route1129W` and an
integral comparison. The remaining difference term is supplied by the existing assembly for
`route1129W - z * route1129H`. Constants are enlarged only after the common real factor is
proved nonnegative. The integration bounds use real division, and `z = 0` is allowed.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_bound

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Window integral of the untouched reference term. On the second upper window, bound
the squared integral of `route1129W` by the common size factor. This is the principal-window
input after its filtered sum has disappeared. -/
theorem LEAF_f8732_principal_upper_window_second_reference_W_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Integral comparison for the reference term. Use the pointwise decomposition
`zH = W - (W - zH)`, integrate the squared-norm comparison on the second upper window, and
bound the result by twice the squared `W` integral plus twice the squared difference integral. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) +
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
  set a : ℝ := 9 * x ^ (11 / 20 + ε) / 4
  set b : ℝ := 3 * x ^ (11 / 20 + ε)
  have hY : 0 < x ^ (11 / 20 + ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact lt_of_lt_of_le ha hy.1
  obtain ⟨hWc, hHc⟩ :=
    route1129_523_continuity ε (upperNormCoeff ε (fun x m => v / D x m)) x q hz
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
      ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 +
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := by
    intro y
    have hnorm : ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ≤
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ +
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ := by
      rw [show z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y =
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            (route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
              z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y) by ring]
      exact norm_sub_le _ _
    nlinarith [hnorm, sq_nonneg
      (‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ -
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖),
      norm_nonneg (route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z),
      norm_nonneg (route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)]
  have hintg : IntervalIntegrable (fun y : ℝ =>
      2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 +
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume a b := (hintW.const_mul 2).add (hintD.const_mul 2)
  have hmono := intervalIntegral.integral_mono_on hab hintH hintg (fun y _ => hpt y)
  have hsplit : ∫ y in a..b,
      (2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 +
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) =
      2 * (∫ y in a..b,
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) +
      2 * (∫ y in a..b,
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
    rw [intervalIntegral.integral_add (hintW.const_mul 2) (hintD.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact hmono.trans_eq hsplit

/-- The second-window reference `H` estimate, assembled from the `W` bound, the integral
comparison, and the existing difference-term estimate on the larger window. -/
theorem LEAF_f8732_principal_upper_window_second_reference_H_bound_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    LEAF_f8732_principal_upper_window_second_reference_W_bound
      h4 h9 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C0, hC0⟩ := route1129_523_assembly hε hε8 v hc hDc A hA
  refine ⟨2 * |C1| + 2 * |C0| + 2, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hxC1 : C1 ≤ x := by
    linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C0]
  have hxC0 : C0 ≤ x := by
    linarith [le_abs_self C0, abs_nonneg C1, abs_nonneg C0]
  have hx1 : 1 ≤ x := by
    linarith [abs_nonneg C1, abs_nonneg C0]
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := by
    refine le_trans (div_nonneg ?_ ?_) hzlo
    · positivity
    · linarith
  have htri :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison
      (ε := ε) v (D := D) x hx1 q z hz0
  have hW0 := hC1 x hxC1 q hq hqQ z hzlo hzhi
  obtain ⟨hDint, hDbound⟩ := hC0 x hxC0 q hq hqQ z hzlo hzhi
  have hlo : x ^ (11 / 20 + ε) / 2 ≤ 9 * x ^ (11 / 20 + ε) / 4 := by linarith
  have hmid : 9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  have hnnf : 0 ≤ᵐ[volume.restrict (Set.Ioc (x ^ (11 / 20 + ε) / 2)
      (3 * x ^ (11 / 20 + ε)))]
      (fun y : ℝ => ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) :=
    ae_of_all _ (fun y => by positivity)
  have hmono := intervalIntegral.integral_mono_interval hlo hmid le_rfl hnnf hDint
  have hdiff0 := hmono.trans hDbound
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hlog : 0 ≤ Real.log x ^ (-A) :=
      Real.rpow_nonneg (Real.log_nonneg hx1) _
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hY.le) hlog
  have e : ∀ c' : ℝ,
      c' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
        c' * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun c' => by ring
  rw [e] at hW0 hdiff0 ⊢
  have hW_abs :
      ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
        |C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hW0.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hR)
  have hdiff_abs :
      ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        |C0| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hdiff0.trans (mul_le_mul_of_nonneg_right (le_abs_self C0) hR)
  calc
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
      ≤ 2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) +
        2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := htri
    _ ≤ 2 * (|C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))) +
        2 * (|C0| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hW_abs (by norm_num))
        (mul_le_mul_of_nonneg_left hdiff_abs (by norm_num))
    _ = (2 * |C1| + 2 * |C0|) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      ring
    _ ≤ (2 * |C1| + 2 * |C0| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hR

end LeanLab.BHP1997.DecompF8732
