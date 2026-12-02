import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_relative1129
import LeanLab.LanguascoPintzZaccagnini2007.Audit2Sanity1129
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Corollary 4.2 on both windows follows from the relative explicit formula and the two
remaining zero estimates. The real zero input is supplied by the proof on main.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- Journal page 775, Corollary 4.2, and Pintz ELAZ page 245, display 15.18.
Both windows follow from the relative proof-paper formula, Jutila's density bound and
Iwaniec's nonreal zero free region. The real zero bound is supplied unconditionally. -/
theorem cor42_pair_of_relative758 (hexp : ElazTheorem10Relative1129)
    (hdensity : JutilaStatement481) (hregion : IwaniecStatement481) :
    Cor42OnWindow131 evenJ131 ∧
      (Cor42OnWindow131 evenJ131 → Cor42OnWindow131 evenWindow131) :=
  ⟨cor42_on_window_of_elaz_relative1129 evenJ131 evenJ_subset_window1762
      hexp hdensity real_zero_bound481 hregion,
    fun _ => cor42_window_of_elaz_relative1129 hexp hdensity real_zero_bound481 hregion⟩

/-- Pintz page 5, displays 1.20 to 1.22. At an actual primitive character pair the
decay factor is strictly below one above the proposed threshold. The coarse
singular series bound therefore does not give the sharp estimate by transitivity. -/
theorem pintz_coarse_bound_too_large758 :
    ∃ χ : DirichletCharacter ℂ 127, χ.IsPrimitive ∧
      let U := pintzU1129 χ (1 : DirichletCharacter ℂ 1) 2
      Real.exp 4 ≤ U ∧ Sing 2 * Real.log U ^ 2 / Real.sqrt U < Sing 2 := by
  have hp : Nat.Prime 127 := by decide
  have hunit : IsUnit (2 : ZMod 127) := (ZMod.isUnit_iff_coprime 2 127).mpr (by decide)
  have htwo : (2 : ZMod 127) ≠ 1 := by decide
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ htwo
  have hne : χ ≠ 1 := by
    intro he
    rw [he] at hχ
    exact hχ (MulChar.one_apply hunit)
  have hprim : χ.IsPrimitive := by
    rcases (Nat.dvd_prime hp).mp χ.conductor_dvd_level with h | h
    · exact (hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)).elim
    · exact h
  refine ⟨χ, hprim, ?_⟩
  dsimp only
  have hprod : (DirichletCharacter.changeLevel (Nat.dvd_lcm_left 127 1) χ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right 127 1)
        (1 : DirichletCharacter ℂ 1)).conductor ≤ 127 := by
    exact Nat.le_of_dvd (by decide : 0 < Nat.lcm 127 1)
      (DirichletCharacter.conductor_dvd_level _)
  rw [DirichletCharacter.changeLevel_one, mul_one] at hprod
  have hU : pintzU1129 χ (1 : DirichletCharacter ℂ 1) 2 = 127 ^ 2 := by
    unfold pintzU1129
    norm_num [show Nat.gcd 127 1 = 1 by decide, show Nat.gcd 2 127 = 1 by decide,
      show Nat.gcd 2 1 = 1 by decide]
    omega
  rw [hU]
  have hnonneg : 0 ≤ Real.log ((127 : ℝ) ^ 2) := Real.log_nonneg (by norm_num)
  have hlog : Real.log ((127 : ℝ) ^ 2) < 10 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ 14) := Real.log_le_log (by norm_num) (by norm_num)
      _ < 10 := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hthreshold : Real.exp 4 ≤ (127 : ℝ) ^ 2 := by
    calc
      Real.exp 4 ≤ Real.exp (10 * Real.log 2) := Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      _ = (2 : ℝ) ^ 10 := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
        norm_num
      _ ≤ (127 : ℝ) ^ 2 := by norm_num
  refine ⟨hthreshold, ?_⟩
  have hS : 0 < Sing 2 := zero_lt_one.trans_le (audit2_sing_ge_one1129 (by decide) (by decide))
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 127)]
  apply (div_lt_iff₀ (by norm_num)).mpr
  apply mul_lt_mul_of_pos_left _ hS
  nlinarith only [sq_nonneg (Real.log ((127 : ℝ) ^ 2)),
    mul_nonneg hnonneg (sub_nonneg.mpr hlog.le)]

end LeanLab.LPZ2007
