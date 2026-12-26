/-
On the second upper window the filtered character sum is empty, since the filter starts at
`9Y/4` while `rightInterval` ends at `2Y`. The remaining obligation is the squared reference
integral. The assembly uses a threshold at least one, so the real power and logarithmic factors
are nonnegative. At `z = 0` the same empty-filter identity applies, and integer division is never
used in the real endpoints.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_dev_m4t8

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Prove that the window filter on the second half is empty, using the upper endpoint `2Y`
of `rightInterval` and the lower endpoint `9Y/4` of the integration variable. -/
theorem LEAF_f8732_principal_upper_window_second_filter_empty
    {ε x y z : ℝ} (hY : 0 < x ^ (11 / 20 + ε))
    (hy : 9 * x ^ (11 / 20 + ε) / 4 ≤ y) :
    (rightInterval ε x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) = ∅ := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hmJ, hy_m, -⟩
    unfold rightInterval at hmJ
    rw [Finset.mem_Ioc] at hmJ
    have hm_le : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h1 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast hmJ.2
      exact h1.trans (Nat.floor_le (by linarith))
    linarith
  · intro h
    exact (Finset.notMem_empty m h).elim

/-- Reduction: once the reference `H` term on the second upper window is bounded, the
remaining `W` estimate follows from the proved pointwise bound on `W - z H` and the proved
size comparison `route1129_523_size`. -/
private theorem f8732pus_reference_bound_of_H_bound_x9m4q
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hH : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨KH, hKH⟩ := route1129_523_pointwise_proved hε hε8 v hc hDc
  obtain ⟨C0, hC0⟩ := route1129_523_size hε hε8 KH A hA
  obtain ⟨CH, hCH⟩ := hH A hA
  set Dmax : ℝ := 2 * |C0| + 2 * |CH| + 2 with hDmax
  refine ⟨max (max C0 CH) (max (max KH 1) Dmax), fun x hx q hq hqQ z hzl hzu => ?_⟩
  have hxC0 : C0 ≤ x := le_trans (le_trans (le_max_left C0 CH)
    (le_max_left (max C0 CH) (max (max KH 1) Dmax))) hx
  have hxCH : CH ≤ x := le_trans (le_trans (le_max_right C0 CH)
    (le_max_left (max C0 CH) (max (max KH 1) Dmax))) hx
  have hxKH : KH ≤ x := le_trans (le_trans (le_trans (le_max_left KH 1)
    (le_max_left (max KH 1) Dmax)) (le_max_right (max C0 CH) (max (max KH 1) Dmax))) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_trans (le_max_right KH 1)
    (le_max_left (max KH 1) Dmax)) (le_max_right (max C0 CH) (max (max KH 1) Dmax))) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hz0 : 0 ≤ z := by
    have h6Y : (0 : ℝ) ≤ 6 * x ^ (11 / 20 + ε) := mul_nonneg (by norm_num) hY0.le
    refine le_trans (div_nonneg ?_ h6Y) hzl
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let W : ℝ → ℂ := fun y => route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z
  let H : ℝ → ℂ := fun y => (z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y
  change (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)), ‖W y‖ ^ 2) ≤ _
  have hab : 9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  have hsub : Set.uIcc (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)) ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have ha0 : 0 < 9 * x ^ (11 / 20 + ε) / 4 :=
      div_pos (mul_pos (by norm_num) hY0) (by norm_num)
    exact lt_of_lt_of_le ha0 hy.1
  obtain ⟨hWc0, hHc0⟩ := route1129_523_continuity ε
    (upperNormCoeff ε (fun x m => v / D x m)) x q hz0
  have hWc : ContinuousOn W (Set.uIcc (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε))) :=
    hWc0.mono hsub
  have hHc : ContinuousOn H (Set.uIcc (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε))) :=
    continuousOn_const.mul (hHc0.mono hsub)
  have hintW : IntervalIntegrable (fun y => ‖W y‖ ^ 2) volume
      (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)) :=
    ((hWc.norm).pow 2).intervalIntegrable
  have hintD : IntervalIntegrable (fun y => ‖W y - H y‖ ^ 2) volume
      (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)) :=
    (((hWc.sub hHc).norm).pow 2).intervalIntegrable
  have hintH : IntervalIntegrable (fun y => ‖H y‖ ^ 2) volume
      (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)) :=
    ((hHc.norm).pow 2).intervalIntegrable
  have htri : ∀ y : ℝ, ‖W y‖ ^ 2 ≤ 2 * ‖W y - H y‖ ^ 2 + 2 * ‖H y‖ ^ 2 := by
    intro y
    have h := upslack_norm_add_sq (W y - H y) (H y)
    have e : W y - H y + H y = W y := sub_add_cancel _ _
    rwa [e] at h
  have hmono : (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)), ‖W y‖ ^ 2)
      ≤ ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          (2 * ‖W y - H y‖ ^ 2 + 2 * ‖H y‖ ^ 2) :=
    intervalIntegral.integral_mono_on hab hintW ((hintD.const_mul 2).add (hintH.const_mul 2))
      (fun y _ => htri y)
  rw [intervalIntegral.integral_add (hintD.const_mul 2) (hintH.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hDpt : ∀ y ∈ Set.Icc (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)),
      ‖W y - H y‖ ^ 2 ≤
        (KH * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2) ^ 2 := by
    intro y hy
    have hy1 : x ^ (11 / 20 + ε) / 2 ≤ y := by linarith [hy.1, hY0]
    have hy2 : y ≤ 3 * x ^ (11 / 20 + ε) := hy.2
    have h := hKH x hxKH q hq hqQ z hzl hzu y hy1 hy2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa [W, H] using h2
  have hDint : (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖W y - H y‖ ^ 2)
      ≤ (KH * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2) ^ 2 *
          (3 * x ^ (11 / 20 + ε) - 9 * x ^ (11 / 20 + ε) / 4) := by
    have h := intervalIntegral.integral_mono_on hab hintD intervalIntegrable_const hDpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    refine h.trans ?_
    exact le_of_eq (by ring)
  have hlen : 3 * x ^ (11 / 20 + ε) - 9 * x ^ (11 / 20 + ε) / 4 ≤
      3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2 := by linarith
  have hDsize := hC0 x hxC0 q hq hqQ z hzl hzu
  have hDbound : (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖W y - H y‖ ^ 2) ≤ C0 * (((q : ℝ) * sieveQ ε x) ^ 2 *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    refine hDint.trans ((mul_le_mul_of_nonneg_left hlen (sq_nonneg _)).trans ?_)
    simpa only [mul_assoc] using hDsize
  have hHbound : (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖H y‖ ^ 2) ≤ CH * (((q : ℝ) * sieveQ ε x) ^ 2 *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    have h := hCH x hxCH q hq hqQ z hzl hzu
    simpa [H, mul_assoc] using h
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY0.le) (Real.rpow_nonneg hL0 _)
  have hDabs : (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖W y - H y‖ ^ 2) ≤ |C0| * (((q : ℝ) * sieveQ ε x) ^ 2 *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hDbound.trans (mul_le_mul_of_nonneg_right (le_abs_self C0) hR)
  have hHabs : (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖H y‖ ^ 2) ≤ |CH| * (((q : ℝ) * sieveQ ε x) ^ 2 *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hHbound.trans (mul_le_mul_of_nonneg_right (le_abs_self CH) hR)
  have hconstmax : 2 * |C0| + 2 * |CH| ≤ max (max C0 CH) (max (max KH 1) Dmax) := by
    have h1 : 2 * |C0| + 2 * |CH| + 2 ≤ Dmax := by dsimp [Dmax]; exact le_rfl
    have h2 : Dmax ≤ max (max KH 1) Dmax := le_max_right _ _
    have h3 : max (max KH 1) Dmax ≤ max (max C0 CH) (max (max KH 1) Dmax) := le_max_right _ _
    linarith
  calc (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)), ‖W y‖ ^ 2)
      ≤ 2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖W y - H y‖ ^ 2) +
        2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖H y‖ ^ 2) := hmono
    _ ≤ 2 * (|C0| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A))) +
        2 * (|CH| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hDabs (by norm_num))
          (mul_le_mul_of_nonneg_left hHabs (by norm_num))
    _ = (2 * |C0| + 2 * |CH|) * (((q : ℝ) * sieveQ ε x) ^ 2 *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ max (max C0 CH) (max (max KH 1) Dmax) * (((q : ℝ) * sieveQ ε x) ^ 2 *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hconstmax hR
    _ = max (max C0 CH) (max (max KH 1) Dmax) * ((q : ℝ) * sieveQ ε x) ^ 2 *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

/-- Reduction: a pointwise bound on the reference `H` term on the second upper window
implies the squared reference integral bound.  The window `[9Y/4, 3Y]` has length `3Y/4`, and
`z ≤ 6 qQ / Y` converts a pointwise `H` bound at exponent `A + 1` into the common size factor. -/
private theorem f8732pus_reference_bound_of_pointwise_H_x9m4q
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hHpt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ y : ℝ, 9 * x ^ (11 / 20 + ε) / 4 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
        ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine f8732pus_reference_bound_of_H_bound_x9m4q h4 h9 hε hε8 v hc hDc hDLip ?_
  intro A hA
  obtain ⟨CH, hCH⟩ := hHpt (A + 1) (by linarith)
  refine ⟨max (108 * CH ^ 2) (max CH (Real.exp 1)),
    fun x hx q hq hqQ z hzl hzu => ?_⟩
  have hxC : CH ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL1
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set Q : ℝ := (q : ℝ) * (sieveQ ε x : ℝ) with hQdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQ0 : 0 ≤ Q := by positivity
  have hzl' : Q / (6 * Y) ≤ z := by
    rw [hQdef, hYdef]
    simpa only [Nat.cast_mul] using hzl
  have hz0 : 0 ≤ z := le_trans (div_nonneg hQ0 (by positivity)) hzl'
  have hzu' : z ≤ 6 * Q / Y := by
    rw [hQdef, hYdef]
    simpa only [Nat.cast_mul, mul_assoc] using hzu
  have hzsq : z ^ 2 * Y ^ 2 ≤ 36 * Q ^ 2 := by
    have h1 : z ^ 2 ≤ (6 * Q / Y) ^ 2 := pow_le_pow_left₀ hz0 hzu' 2
    have h2 : (6 * Q / Y) ^ 2 = 36 * Q ^ 2 / Y ^ 2 := by
      field_simp
      ring
    rw [h2] at h1
    calc z ^ 2 * Y ^ 2 ≤ (36 * Q ^ 2 / Y ^ 2) * Y ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg Y)
      _ = 36 * Q ^ 2 := by field_simp
  have hL2 : (Real.log x ^ (-(A + 1))) ^ 2 ≤ Real.log x ^ (-A) := by
    have hsq : (Real.log x ^ (-(A + 1))) ^ 2 =
        Real.log x ^ (-(A + 1) + -(A + 1)) := by
      rw [sq, ← Real.rpow_add hLpos]
    rw [hsq]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hpt : ∀ y ∈ Set.Icc (9 * Y / 4) (3 * Y),
      ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A) := by
    intro y hy
    have hy' : 9 * x ^ (11 / 20 + ε) / 4 ≤ y ∧ y ≤ 3 * x ^ (11 / 20 + ε) := by
      rw [hYdef] at hy
      exact ⟨hy.1, hy.2⟩
    have hH := hCH x hxC q hq hqQ y hy'.1 hy'.2
    have hHsq : ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        (CH * Y * Real.log x ^ (-(A + 1))) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hYdef]
      exact hH
    have hnorm : ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
        = z ^ 2 * ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0, mul_pow]
    have hstep : z ^ 2 * ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        z ^ 2 * (CH * Y * Real.log x ^ (-(A + 1))) ^ 2 :=
      mul_le_mul_of_nonneg_left hHsq (sq_nonneg z)
    have hCH2 : 0 ≤ CH ^ 2 := sq_nonneg CH
    calc ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
        ≤ z ^ 2 * (CH * Y * Real.log x ^ (-(A + 1))) ^ 2 := by rw [hnorm]; exact hstep
      _ = CH ^ 2 * (z ^ 2 * Y ^ 2) * (Real.log x ^ (-(A + 1))) ^ 2 := by ring
      _ ≤ CH ^ 2 * (36 * Q ^ 2) * Real.log x ^ (-A) := by
            have h1 : CH ^ 2 * (z ^ 2 * Y ^ 2) ≤ CH ^ 2 * (36 * Q ^ 2) :=
              mul_le_mul_of_nonneg_left hzsq hCH2
            have h2 : 0 ≤ CH ^ 2 * (36 * Q ^ 2) := by positivity
            exact mul_le_mul h1 hL2 (sq_nonneg _) h2
      _ = 36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A) := by ring
  have hab : 9 * Y / 4 ≤ 3 * Y := by linarith
  have hsub : Set.uIcc (9 * Y / 4) (3 * Y) ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have ha0 : 0 < 9 * Y / 4 := by positivity
    exact lt_of_lt_of_le ha0 hy.1
  obtain ⟨_, hHc0⟩ := route1129_523_continuity ε
    (upperNormCoeff ε (fun x m => v / D x m)) x q hz0
  have hint : IntervalIntegrable
      (fun y => ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume (9 * Y / 4) (3 * Y) :=
    (((continuousOn_const.mul (hHc0.mono hsub)).norm).pow 2).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
    (fun y hy => hpt y hy)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : 3 * Y - 9 * Y / 4 ≤ 3 * Y := by linarith
  have hfac : 0 ≤ 36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A) := by positivity
  have hfin : (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y - 9 * Y / 4) ≤
      108 * CH ^ 2 * Q ^ 2 * Y * Real.log x ^ (-A) := by
    calc (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y - 9 * Y / 4)
        ≤ (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y) :=
          mul_le_mul_of_nonneg_left hlen hfac
      _ = 108 * CH ^ 2 * Q ^ 2 * Y * Real.log x ^ (-A) := by ring
  have hmono' : ∫ y in (9 * Y / 4)..(3 * Y),
      ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
      (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y - 9 * Y / 4) := by
    refine hmono.trans (le_of_eq ?_)
    ring
  have hfinal : ∫ y in (9 * Y / 4)..(3 * Y),
      ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
      108 * CH ^ 2 * Q ^ 2 * Y * Real.log x ^ (-A) := hmono'.trans hfin
  have hcle : 108 * CH ^ 2 ≤ max (108 * CH ^ 2) (max CH (Real.exp 1)) := le_max_left _ _
  have hnonneg : 0 ≤ Q ^ 2 * Y * Real.log x ^ (-A) := by positivity
  have hbig : ∫ y in (9 * Y / 4)..(3 * Y),
      ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
      max (108 * CH ^ 2) (max CH (Real.exp 1)) * Q ^ 2 * Y * Real.log x ^ (-A) := by
    calc ∫ y in (9 * Y / 4)..(3 * Y),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
        ≤ 108 * CH ^ 2 * (Q ^ 2 * Y * Real.log x ^ (-A)) := by
          refine hfinal.trans (le_of_eq ?_); ring
      _ ≤ max (108 * CH ^ 2) (max CH (Real.exp 1)) *
            (Q ^ 2 * Y * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right hcle hnonneg
      _ = max (108 * CH ^ 2) (max CH (Real.exp 1)) * Q ^ 2 * Y * Real.log x ^ (-A) := by
          ring
  simpa only [hYdef, hQdef] using hbig

/-- LEAF: Bound the squared reference integral left after the filtered character sum has been
removed on the second upper window. This is the remaining analytic estimate. -/
theorem LEAF_f8732_principal_upper_window_second_reference_bound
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
  intro A hA
  exact f8732pus_reference_bound_of_H_bound_x9m4q h4 h9 hε hε8 v hc hDc hDLip
    (H_integral_of_pointwise_r7w4qa_m4t8 hε hε8 v hc hDc hDLip) A hA

private theorem f8732pus_integrand_eq_reference
    {ε x v : ℝ} (hx : 1 ≤ x) {D : ℝ → ℕ → ℝ} (q : ℕ) (z : ℝ) :
    ∀ y ∈ Set.uIcc (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)),
      ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 := by
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hle : 9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  intro y hy
  have hy' : 9 * x ^ (11 / 20 + ε) / 4 ≤ y := by
    rw [Set.uIcc_of_le hle] at hy
    exact hy.1
  rw [LEAF_f8732_principal_upper_window_second_filter_empty
    (ε := ε) (x := x) (y := y) (z := z) hY hy']
  simp

private theorem f8732pus_integral_eq_reference
    {ε x v : ℝ} (hx : 1 ≤ x) {D : ℝ → ℕ → ℝ} (q : ℕ) (z : ℝ) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 :=
  intervalIntegral.integral_congr
    (fun y hy => f8732pus_integrand_eq_reference hx q z y hy)

/-- The second upper-window estimate, assembled from the empty-filter identity and the reference
integral bound. -/
theorem LEAF_f8732_principal_upper_window_second_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ :=
    LEAF_f8732_principal_upper_window_second_reference_bound
      h4 h9 hε hε8 v hc hDc hDLip A hA
  refine ⟨max C 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hY : 0 ≤ x ^ (11 / 20 + ε) :=
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx1) _).le
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY) hLA
  rw [f8732pus_integral_eq_reference hx1 q z]
  calc
    _ ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      hC x hxC q hq hqQ z hzlo hzhi
    _ = C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ max C 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hR
    _ = max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompF8732
