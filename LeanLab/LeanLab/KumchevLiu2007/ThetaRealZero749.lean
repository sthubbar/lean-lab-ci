/-
The real zero contribution to the short interval argument cited on P0088 page 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.DirichletZF.Siegel
import LeanLab.PNTPort.BV.Helpers

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open LeanLab.PNTPort.DirichletZF

/-- Siegel's theorem at exponent one over twice B plus two puts each real zero
of a real nonprincipal character a constant over the square root of log X below one. -/
theorem real_zero_gap_log_moduli (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 8 ≤ Real.log X → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → χ ^ 2 = 1 → ∀ β : ℝ, β ≤ 1 → DirichletCharacter.LFunction χ β = 0 →
      β ≤ 1 - c / Real.sqrt (Real.log X) := by
  let s := 1 / (2 * (B + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨c, hc, hSiegel⟩ := siegel_zero s hs
  refine ⟨c, hc, ?_⟩
  intro X hL q _ hqX χ hχ hreal β hβ hroot
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  let : NeZero (8 * q) := ⟨Nat.mul_ne_zero (by decide) hq.ne'⟩
  have hdvd : q ∣ 8 * q := Dvd.intro_left 8 rfl
  have hlift : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hdvd χ) β = 0 := by
    rw [L_lift hdvd hχ, hroot, zero_mul]
  have hzero := hSiegel (8 * q) (by omega) (DirichletCharacter.changeLevel hdvd χ)
    (lift_ne_one hdvd hχ) (lift_sq hdvd hreal) β hβ hlift
  have hLp : 0 < Real.log X := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm : ((8 * q : ℕ) : ℝ) ≤ Real.log X ^ (B + 1) := by
    push_cast
    rw [Real.rpow_add hLp, Real.rpow_one]
    calc 8 * (q : ℝ) ≤ Real.log X * Real.log X ^ B := mul_le_mul hL hqX hq0.le hLp.le
         _ = _ := mul_comm _ _
  have hg := Real.rpow_le_rpow_of_nonpos (x := ((8 * q : ℕ) : ℝ)) (by positivity) hm (neg_nonpos.mpr hs.le)
  have he : (Real.log X ^ (B + 1)) ^ (-s) = (Real.sqrt (Real.log X))⁻¹ := by
    rw [← Real.rpow_mul hLp.le, show (B + 1) * (-s) = -(1 / 2 : ℝ) by
      dsimp [s]; field_simp, Real.rpow_neg hLp.le, ← Real.sqrt_eq_rpow]
  rw [he] at hg
  change β ≤ 1 - c * ((8 * q : ℕ) : ℝ) ^ (-s) at hzero
  rw [div_eq_mul_inv]
  exact hzero.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hg hc.le) _)

/-- The contribution of a complex zero over an interval retains its length.
This is the termwise estimate in the explicit formula route on P0088 page 15. -/
theorem complex_zero_increment_le {ρ : ℂ} {u v : ℝ} (hρ : ρ.re ≤ 1)
    (hu : 0 < u) (huv : u ≤ v) :
    ‖((v : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ‖ ≤ (v-u) * u ^ (ρ.re - 1) := by
  by_cases hz : ρ = 0
  · subst ρ
    simpa using mul_nonneg (sub_nonneg.mpr huv) (Real.rpow_nonneg hu.le ((0 : ℂ).re - 1))
  have hder : ∀ x ∈ Set.Icc u v, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ ρ / ρ)
      ((x : ℂ) ^ (ρ - 1)) (Set.Icc u v) x := by
    intro x hx
    have hd := hasDerivAt_ofReal_cpow_const' ((hu.trans_le hx.1).ne')
      (r := ρ-1) (by simpa only [ne_eq, sub_eq_neg_self] using hz)
    simpa only [sub_add_cancel] using hd.hasDerivWithinAt
  have hd : ∀ x ∈ Set.Ico u v, ‖(x : ℂ) ^ (ρ - 1)‖ ≤ u ^ (ρ.re - 1) := by
    intro x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hu.trans_le hx.1), Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hu hx.1 (sub_nonpos.mpr hρ)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hd v (Set.right_mem_Icc.mpr huv)
  simpa only [sub_div, mul_comm] using h

/-- Each real zero contributes this divided difference to a short interval.
Taking the difference before estimating it preserves the interval length. -/
theorem real_zero_increment_le {β u v : ℝ} (hβ : β ≤ 1) (hu : 0 < u) (huv : u ≤ v) :
    |(v ^ β - u ^ β) / β| ≤ (v - u) * u ^ (β - 1) := by
  have h := complex_zero_increment_le (ρ := (β : ℂ)) hβ hu huv
  rwa [← Complex.ofReal_cpow (hu.le.trans huv), ← Complex.ofReal_cpow hu.le,
    ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs] at h

/-- A Siegel gap of size c divided by the square root of log X gives exponential
decay for the derivative of the real zero term throughout the upper half window. -/
theorem real_zero_weight_le {X u β c : ℝ} (hX : 1 < X) (hu : Real.sqrt X ≤ u)
    (hc : 0 < c) (hβ : β ≤ 1 - c / Real.sqrt (Real.log X)) :
    u ^ (β - 1) ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log X)) := by
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX
  have ht := Real.sqrt_pos.mpr hL
  have hβ1 : β - 1 ≤ -(c / Real.sqrt (Real.log X)) := by linarith
  have hsign : β - 1 ≤ 0 := hβ1.trans (neg_nonpos.mpr (div_nonneg hc.le ht.le))
  calc
    u ^ (β - 1) ≤ (Real.sqrt X) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hx0) hu hsign
    _ = Real.exp (Real.log X / 2 * (β - 1)) := by
      rw [Real.rpow_def_of_pos (Real.sqrt_pos.mpr hx0), Real.log_sqrt hx0.le]
    _ ≤ Real.exp (Real.log X / 2 * -(c / Real.sqrt (Real.log X))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβ1 (by positivity))
    _ = _ := by
      congr 1
      set t := Real.sqrt (Real.log X)
      have ht2 : t ^ 2 = Real.log X := Real.sq_sqrt hL.le
      rw [← ht2]
      field_simp [ht.ne']

/-- For polylogarithmic moduli the real zero term on a short interval has
arbitrary logarithmic saving times the actual interval length. This handles
the possible exceptional real zero in the argument cited on P0088 page 15. -/
theorem real_zero_short_interval (A B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 2 ≤ X → 8 ≤ Real.log X → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → χ ^ 2 = 1 → ∀ β : ℝ, β ≤ 1 → DirichletCharacter.LFunction χ β = 0 →
      ∀ u v : ℝ, Real.sqrt X ≤ u → u ≤ v →
        |(v ^ β - u ^ β) / β| ≤ K * (v - u) * Real.log X ^ (-A) := by
  obtain ⟨c, hc, hgap⟩ := real_zero_gap_log_moduli B hB
  obtain ⟨K, hK, hrate⟩ := LeanLab.PNTPort.BV.exp_neg_sqrt_log_le (c / 2) (by positivity) A
  refine ⟨K, hK, ?_⟩
  intro X h2 h8 q _ hq χ hχ hs β hb hz u v hu huv
  have hx : 0 < X := by linarith
  have hlog : 0 < Real.log X := by linarith
  have hg := hgap X h8 q hq χ hχ hs β hb hz
  have hw := real_zero_weight_le (by linarith : 1 < X) hu hc hg
  calc
    _ ≤ (v-u) * u ^ (β-1) := real_zero_increment_le hb ((Real.sqrt_pos.mpr hx).trans_le hu) huv
    _ ≤ (v-u) * (K / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_left (hw.trans (hrate X h2)) (sub_nonneg.mpr huv)
    _ = _ := by rw [Real.rpow_neg hlog.le]; ring

end LeanLab.KumchevLiu2007.Split1122A12Corr
