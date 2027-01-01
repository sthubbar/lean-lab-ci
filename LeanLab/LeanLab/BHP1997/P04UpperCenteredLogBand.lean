/-
P0069 page 52 display 5.22 and page 53. The low frequencies of the centered upper polynomial.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrincipalLogBand
import LeanLab.BHP1997.UpperCoefficientCore

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Decomp132 DecompC165b

/-- The centered principal polynomial has an arbitrary logarithmic saving for heights
up to any fixed logarithmic power. P0069 page 51 display 5.17 and page 52 display 5.22.
CONDITIONAL on the cumulative density estimate for the raw upper coefficient. -/
theorem p04_upper_centered_log_band
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x ≥ C, ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ t : ℝ, |t| ≤ Real.log x ^ B →
      let Y := x ^ (11 / 20 + ε)
      ‖∑ m ∈ rightInterval ε x,
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) - (v : ℂ) / Real.log Y) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        C * Y ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let a (x : ℝ) (m : ℕ) : ℂ :=
    (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) - (v : ℂ) / Real.log (Y x)
  have hY : ∃ X : ℝ, ∀ x ≥ X, 2 ≤ Y x :=
    ⟨4, fun _ hx => Decomp514a.shortY_ge_of_sq_le hε (by linarith) (by linarith)⟩
  have hP : ∀ L : ℝ, 0 < L → ∃ C : ℝ, ∀ x ≥ C, ∀ i ∈ Finset.Icc ⌊Y x⌋₊ ⌊2 * Y x⌋₊,
      ‖∑ m ∈ (Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊).filter (fun m => m ≤ i), a x m‖ ≤
        C * Y x * Real.log x ^ (-L) := by
    intro L hL
    obtain ⟨C, hC⟩ := upper_slack_short_distribution_of_profile hε hε8 v hc hDc hDLip hDpre L hL
    refine ⟨max (max C (Real.exp 1)) 4, ?_⟩
    intro x hx i hi
    have hxC : C ≤ x := (le_max_left C _).trans ((le_max_left _ _).trans hx)
    have hxexp : Real.exp 1 ≤ x := (le_max_right C _).trans ((le_max_left _ _).trans hx)
    have hxpos : 0 < x := (Real.exp_pos _).trans_le hxexp
    have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
    have hQ : (1 : ℝ) ≤ Real.log x ^ L := Real.one_le_rpow hlog hL.le
    have hYpos : 0 ≤ Y x := Real.rpow_nonneg hxpos.le _
    have hi' : (i : ℝ) ≤ 2 * Y x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2).trans (Nat.floor_le (by positivity))
    have hb := hC x hxC 1 le_rfl (by simpa only [Nat.cast_one] using hQ)
      (1 : DirichletCharacter ℂ 1) i hi'
    have hchar (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
      rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
    have hdelta : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by simp [Thm2.delta]
    have he : ‖∑ m ∈ (Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊).filter (fun m => m ≤ i), a x m‖ ≤
        C * Y x * Real.log x ^ (-L) := by
      simpa only [Y, a, rightInterval, Nat.cast_le, hchar, hdelta, mul_one, one_mul] using hb
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hYpos)
      (Real.rpow_nonneg (by linarith) _))
  obtain ⟨C, hC⟩ := p04_dirichlet_log_band_of_prefix Y hY a hP hB hA
  refine ⟨C, fun x hx q hq hqQ t ht => ?_⟩
  simp only [upper_normalized_principal_eq hε hε8 hq hqQ]
  exact hC x hx t ht

end LeanLab.BHP1997.DecompC165d
