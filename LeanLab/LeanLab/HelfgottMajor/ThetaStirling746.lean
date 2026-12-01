import LeanLab.HelfgottMajor.BookZeroS1127d
import LeanLab.HelfgottMajor.SPLIT_S1_theta_limit_wired

/-!
The corrected Stirling estimate for Riemann Siegel theta from Helfgott Part I, page 73.
The proof uses the checked theta limit and the explicit digamma bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex Filter Topology MeasureTheory
open BookZeroS1127c

/-- The corrected Stirling step for the theta term in display 3.62 on page 73.
The Stirling correction to theta is one over 48 T. -/
theorem theta_stirling_wired {T : ℝ} (hT : 14 ≤ T) :
    |rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) - 1 / (48 * T)| ≤
      0.002 / T ^ 3 := by
  let g (t : ℝ) := rsTheta t -
    (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t))
  let g' (t : ℝ) :=
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)) / 2
  have hgd (t : ℝ) (ht : 0 < t) : HasDerivAt g (g' t) t := by
    have hlog : Real.log (t / (2 * Real.pi)) + Real.log Real.pi = Real.log (t / 2) := by
      rw [← Real.log_mul (by positivity) Real.pi_pos.ne']
      congr 1
      field_simp
    refine ((theta_hasDerivAt t).sub (theta0_hasDerivAt ht)).congr_deriv ?_
    dsimp [g']
    rw [← hlog]
    field_simp
    ring
  have hgb (t : ℝ) (ht : 14 ≤ t) : |g' t| ≤ 0.005 / t ^ 4 := by
    dsimp [g']
    rw [abs_div, abs_two]
    have h := div_le_div_of_nonneg_right (BookZeroS1127d.digamma_line_of ht) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    ring
  have hcorrection : Tendsto (fun t : ℝ => 1 / (48 * t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc] using
      (tendsto_const_nhds (x := (48 : ℝ)⁻¹)).mul tendsto_inv_atTop_zero
  have hglim : Tendsto g atTop (𝓝 0) := by
    have h := SPLIT_S1_theta_limit_wired.theta_limit_wired.sub hcorrection
    rw [sub_zero] at h
    simpa only [g, sub_add_eq_sub_sub] using h
  have hbudget : Tendsto (fun t : ℝ => 0.002 / t ^ 3) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (0.002 : ℝ))).mul
      ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).inv_tendsto_atTop)
  have control (sign : ℝ) (hsign : |sign| ≤ 1) : sign * g T ≤ 0.002 / T ^ 3 := by
    let f (t : ℝ) := sign * g t - 0.002 / t ^ 3
    have hfd (t : ℝ) (ht : 0 < t) :
        HasDerivAt f (sign * g' t - (-(3 * 0.002) / t ^ 4)) t :=
      ((hgd t ht).const_mul sign).sub (cube_hasDerivAt ht 0.002)
    have hmono : MonotoneOn f (Set.Ici 14) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t => sign * g' t - (-(3 * 0.002) / t ^ 4)) (convex_Ici 14) ?_ ?_ ?_
      · intro t ht
        exact (hfd t (by have := Set.mem_Ici.mp ht; linarith)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        exact (hfd t (by have := Set.mem_Ioi.mp ht; linarith)).hasDerivWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
        have hz : |sign * g' t| ≤ 0.005 / t ^ 4 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hsign (abs_nonneg _)).trans
            (by simpa using hgb t ht14)
        have hp : 0 ≤ t ^ 4 := by positivity
        have hb : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 :=
          div_le_div_of_nonneg_right (by norm_num) hp
        rw [show -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) by ring]
        linarith [(abs_le.mp hz).1]
    have hf : Tendsto f atTop (𝓝 0) := by
      simpa [f] using ((tendsto_const_nhds (x := sign)).mul hglim).sub hbudget
    have htbound : f T ≤ 0 := by
      refine ge_of_tendsto hf ?_
      filter_upwards [eventually_ge_atTop T] with X hX
      exact hmono hT (hT.trans hX) hX
    exact sub_nonpos.mp htbound
  rw [← sub_add_eq_sub_sub]
  change |g T| ≤ 0.002 / T ^ 3
  rw [abs_le]
  constructor
  · linarith [control (-1) (by norm_num)]
  · simpa using control 1 (by norm_num)

example : type_of% @theta_stirling_wired = type_of% @theta_stirling := rfl

/-- The weak count formula of display 3.62 with the theta term discharged.
CONDITIONAL ON the exact Backlund count identity at the selected height. -/
theorem book_362_weak_of_count_identity (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hcount : ZeroCount1623.bookCount χ T = rsTheta T / Real.pi + 1 + BookZeroS1127.zetaS T) :
    |ZeroCount1623.bookCount χ T - ZeroCount1623.bookMain 1 T - 7 / 8 - BookZeroS1127.zetaS T| ≤
      5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hp := Real.pi_pos
  have ht : 0 < T := by linarith
  have hb := theta_stirling_wired hT
  let m := T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8
  have hm : ZeroCount1623.bookMain 1 T = (m + Real.pi / 8) / Real.pi := by
    unfold ZeroCount1623.bookMain
    rw [Nat.cast_one, one_mul,
      show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    dsimp [m]
    field_simp
    ring
  rw [hcount, hm]
  have he : rsTheta T / Real.pi + 1 + BookZeroS1127.zetaS T - (m + Real.pi / 8) / Real.pi -
      7 / 8 - BookZeroS1127.zetaS T = ((rsTheta T - m - 1 / (48 * T)) + 1 / (48 * T)) / Real.pi := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hD : |rsTheta T - m - 1 / (48 * T)| ≤ 0.002 / T ^ 3 := hb
  have hc : 0.002 / T ^ 3 ≤ 0.068 * Real.pi / T ^ 3 :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_gt_three]) (by positivity)
  have ht' : 1 / (48 * T) ≤ 5 / (48 * T) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  calc
    _ ≤ |rsTheta T - m - 1 / (48 * T)| + |1 / (48 * T)| := abs_add_le _ _
    _ ≤ 0.068 * Real.pi / T ^ 3 + 5 / (48 * T) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (48 * T))]
      exact add_le_add (hD.trans hc) ht'
    _ = _ := by
      field_simp
      ring

end LeanLab.HelfgottMajor.BookZeroS1127b
