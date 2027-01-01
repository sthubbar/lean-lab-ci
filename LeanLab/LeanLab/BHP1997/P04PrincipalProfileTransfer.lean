/-
P0069 page 52 display 5.22 and page 53. Stability under a change of the density profile.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04LinearPerronEnergy
import LeanLab.BHP1997.P04HalfLineEnergy
import LeanLab.BHP1997.P04PrincipalLinearization
import LeanLab.BHP1997.Decomp386c

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b MeasureTheory

/-- The display 5.22 bound transfers through a change of density profile whose normalized
coefficients differ by less than every inverse logarithmic power. CONDITIONAL on that
pointwise comparison and on display 5.22 for the second profile. -/
theorem p04_principal_522_of_close_coefficients
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D D' : ℝ → ℕ → ℝ} {c c' K K' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hD : ∀ x m, c ≤ D x m) (hD' : ∀ x m, c' ≤ D' x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hLip' : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D' x m - D' x n| ≤ K' * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hPre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hPre' : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D' x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hClose : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      ∀ m ∈ rightInterval ε x,
        |upperNormCoeff ε (fun x m => v / D x m) x m -
          upperNormCoeff ε (fun x m => v / D' x m) x m| ≤ C * Real.log x ^ (-A))
    (h522 : type_of% (p04_principal_522_k922 hε hε8 v hc' hD' hLip' hPre')) :
    type_of% (p04_principal_522_k922 hε hε8 v hc hD hLip hPre) := by
  intro A hA
  obtain ⟨C, hC⟩ := h522 A hA
  obtain ⟨M, hM, hclose⟩ := hClose (A / 2) (by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (Decomp386c.eventually_low_height_le_power (α := 11 / 20 + ε) (by positivity))
  let E := 648 * (2 + 6 * Real.pi) / (2 * Real.pi) * M ^ 2
  let B := max (max C M) (max (max X (Real.exp 1)) (2 * E + 2 * C))
  refine ⟨B, ?_⟩
  intro x hx q hq hqQ z hz1 hz2 G H
  let Y := x ^ (11 / 20 + ε)
  let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let J := rightInterval ε x
  let P := (q : ℝ) * (sieveQ ε x : ℝ)
  let s (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I
  let cD (m : ℕ) := (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
    (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let cD' (m : ℕ) := (upperNormCoeff ε (fun x m => v / D' x m) x m : ℂ) *
    (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let G' (t : ℝ) := ∑ m ∈ J, cD' m / (m : ℂ) ^ s t
  let g (t : ℝ) := ∑ m ∈ J, (cD m - cD' m) / (m : ℂ) ^ s t
  let V (y : ℝ) := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, g t * (y : ℂ) ^ s t
  let H' (y : ℝ) := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, G' t * (y : ℂ) ^ s t
  let U (y : ℝ) := ∑ _m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
    ((v / Real.log Y : ℝ) : ℂ)
  let F (y : ℝ) := (z : ℂ) * H y - U y
  let F' (y : ℝ) := (z : ℂ) * H' y - U y
  have hxC : C ≤ x := ((le_max_left C M).trans (le_max_left _ _)).trans hx
  have hxM : M ≤ x := ((le_max_right C M).trans (le_max_left _ _)).trans hx
  have hxe : Real.exp 1 ≤ x := ((le_max_right X _).trans
    ((le_max_left _ _).trans (le_max_right _ _))).trans hx
  have hxX : X ≤ x := ((le_max_left X _).trans
    ((le_max_left _ _).trans (le_max_right _ _))).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxe
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hL : 0 < Real.log x := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hTY : T ≤ Y := hX x hxX
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hP : 0 < P := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hQ' : (0 : ℝ) < sieveQ ε x := by exact_mod_cast (show 0 < sieveQ ε x by omega)
    exact mul_pos hq' hQ'
  have hz0 : 0 ≤ z := (by change P / (6 * Y) ≤ z at hz1; exact
    (div_pos hP (by positivity)).le.trans hz1)
  have hzP : z * Y ≤ 6 * P := by
    apply (le_div_iff₀ hY).mp
    simpa only [P, mul_assoc] using hz2
  have hJ (m : ℕ) (hm : m ∈ J) : 0 < m ∧ T ≤ (m : ℝ) := by
    have hm' : ⌊Y⌋₊ < m := (Finset.mem_Ioc.mp hm).1
    refine ⟨by omega, hTY.trans ?_⟩
    exact ((Nat.lt_floor_add_one Y).trans_le (by exact_mod_cast (Nat.succ_le_of_lt hm'))).le
  have hcard : (J.card : ℝ) ≤ 2 * Y := by
    have hN : J.card ≤ ⌊2 * Y⌋₊ := by
      change (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card ≤ _
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    exact (Nat.cast_le.mpr hN).trans (Nat.floor_le (by positivity))
  have hcoeff (m : ℕ) (hm : m ∈ J) : ‖cD m - cD' m‖ ≤ M * Real.log x ^ (-(A / 2)) := by
    dsimp only [cD, cD']
    rw [upper_normalized_principal_eq hε hε8 hq hqQ, upper_normalized_principal_eq hε hε8 hq hqQ,
      ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hclose x hxM m hm
  have hg : Continuous g := DQLeaf518Split.dirichlet_poly_continuous J (fun m => cD m - cD' m)
  have hG : Continuous (fun t => G (s t)) := DQLeaf518Split.dirichlet_poly_continuous J cD
  have hG' : Continuous G' := DQLeaf518Split.dirichlet_poly_continuous J cD'
  have hGsub (t : ℝ) : G (s t) - G' t = g t := by
    change (∑ m ∈ J, cD m / (m : ℂ) ^ s t) - (∑ m ∈ J, cD' m / (m : ℂ) ^ s t) = g t
    simp only [g, sub_div, Finset.sum_sub_distrib]
  have hFsub (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) : F y - F' y = (z : ℂ) * V y := by
    have hy0 : 0 < y := by linarith [hy.1]
    have hyc : Continuous (fun t => (y : ℂ) ^ s t) :=
      Continuous.const_cpow (by dsimp [s]; fun_prop) (Or.inl (by exact_mod_cast hy0.ne'))
    have he : H y - H' y = V y := by
      change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, G (s t) * (y : ℂ) ^ s t) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, G' t * (y : ℂ) ^ s t) = V y
      have h₁ : IntervalIntegrable (fun t => G (s t) * (y : ℂ) ^ s t) volume (-T) T :=
        (hG.mul hyc).intervalIntegrable _ _
      have h₂ : IntervalIntegrable (fun t => G' t * (y : ℂ) ^ s t) volume (-T) T :=
        (hG'.mul hyc).intervalIntegrable _ _
      rw [← mul_sub, ← intervalIntegral.integral_sub h₁ h₂]
      simp only [V, ← sub_mul, hGsub]
    calc
      F y - F' y = (z : ℂ) * (H y - H' y) := by dsimp [F, F']; ring
      _ = _ := by rw [he]
  have hV : ContinuousOn V (Set.Icc (Y / 2) (3 * Y)) :=
    p04_linear_perron_continuousOn g hg (T := T) (b := 3 * Y) (by positivity)
  have hzV : IntervalIntegrable (fun y => ‖(z : ℂ) * V y‖ ^ 2) volume (Y / 2) (3 * Y) :=
    ((continuousOn_const.mul hV).norm.pow 2).intervalIntegrable_of_Icc hab
  have hDiff : IntervalIntegrable (fun y => ‖F y - F' y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    refine IntervalIntegrable.congr (fun y hy => ?_) hzV
    rw [Set.uIoc_of_le hab] at hy
    rw [hFsub y (Set.Ioc_subset_Icc_self hy)]
  obtain ⟨hi', hbound'⟩ := hC x hxC q hq hqQ z hz1 hz2
  have hF'Int : IntervalIntegrable (fun y => ‖F' y‖ ^ 2) volume (Y / 2) (3 * Y) := hi'
  have hDom := (hDiff.const_mul 2).add (hF'Int.const_mul 2)
  have hTri (y : ℝ) : ‖F y‖ ^ 2 ≤ 2 * ‖F y - F' y‖ ^ 2 + 2 * ‖F' y‖ ^ 2 := by
    have hnorm := norm_add_le (F y - F' y) (F' y)
    rw [sub_add_cancel] at hnorm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (by nlinarith only [sq_nonneg (‖F y - F' y‖ - ‖F' y‖)])
  have hH : ContinuousOn H (Set.Icc (Y / 2) (3 * Y)) :=
    p04_linear_perron_continuousOn (fun t => G (s t)) hG (T := T) (b := 3 * Y) (by positivity)
  have hU : Measurable U := Task308.window_sum_measurable J (fun _ => ((v / Real.log Y : ℝ) : ℂ)) z
  have hFmeas : AEStronglyMeasurable F (volume.restrict (Set.Icc (Y / 2) (3 * Y))) :=
    ((continuousOn_const.mul hH).aestronglyMeasurable measurableSet_Icc).sub hU.aestronglyMeasurable
  have hi : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hDom ⊢
    refine Integrable.mono' hDom ((continuous_pow 2).comp_aestronglyMeasurable hFmeas.norm) ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun y _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hTri y)
  have hSum := intervalIntegral.integral_mono_on hab hi
    ((hDiff.const_mul 2).add (hF'Int.const_mul 2)) (fun y _ => hTri y)
  rw [intervalIntegral.integral_add (hDiff.const_mul 2) (hF'Int.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hSum
  refine ⟨hi, ?_⟩
  change (∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2) ≤ B * P ^ 2 * Y * Real.log x ^ (-A)
  have hLexp : (Real.log x ^ (-(A / 2))) ^ 2 = Real.log x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hscale : 0 ≤ P ^ 2 * Y * Real.log x ^ (-A) := by positivity
  have hpert : (∫ y in (Y / 2)..(3 * Y), ‖F y - F' y‖ ^ 2) ≤
      E * P ^ 2 * Y * Real.log x ^ (-A) := by
    have he : (∫ y in (Y / 2)..(3 * Y), ‖F y - F' y‖ ^ 2) =
        z ^ 2 * ∫ y in (Y / 2)..(3 * Y), ‖V y‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le hab] at hy
      rw [hFsub y hy, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]
    have hMvt := p04_half_line_energy_le J (fun m => cD m - cD' m) hJ hcoeff
    have hT0 : 0 ≤ T := (Real.exp_pos _).le
    have hbV := p04_linear_perron_energy g hg hT0 hY
    have hzsq : z ^ 2 * Y ^ 2 ≤ 36 * P ^ 2 := by
      have hsq' := pow_le_pow_left₀ (mul_nonneg hz0 hY.le) hzP 2
      nlinarith
    rw [he]
    calc
      _ ≤ z ^ 2 * ((9 * Y ^ 2 / (2 * Real.pi)) * ∫ t in (-T)..T, ‖g t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbV (sq_nonneg z)
      _ ≤ z ^ 2 * ((9 * Y ^ 2 / (2 * Real.pi)) *
          ((2 + 6 * Real.pi) * (J.card : ℝ) * (M * Real.log x ^ (-(A / 2))) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMvt (by positivity)) (sq_nonneg z)
      _ = (z ^ 2 * Y ^ 2) * ((9 * (2 + 6 * Real.pi) / (2 * Real.pi)) *
          (J.card : ℝ) * (M ^ 2 * Real.log x ^ (-A))) := by rw [mul_pow, hLexp]; ring
      _ ≤ (36 * P ^ 2) * ((9 * (2 + 6 * Real.pi) / (2 * Real.pi)) *
          (2 * Y) * (M ^ 2 * Real.log x ^ (-A))) := by
        gcongr
      _ = _ := by dsimp [E]; ring
  have hB : 2 * E + 2 * C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ ≤ 2 * (∫ y in (Y / 2)..(3 * Y), ‖F y - F' y‖ ^ 2) +
        2 * (∫ y in (Y / 2)..(3 * Y), ‖F' y‖ ^ 2) :=
      hSum
    _ ≤ 2 * (E * P ^ 2 * Y * Real.log x ^ (-A)) +
        2 * (C * P ^ 2 * Y * Real.log x ^ (-A)) := by gcongr
    _ = (2 * E + 2 * C) * (P ^ 2 * Y * Real.log x ^ (-A)) := by ring
    _ ≤ B * (P ^ 2 * Y * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hB hscale
    _ = _ := by ring

end LeanLab.BHP1997.DecompC165d
