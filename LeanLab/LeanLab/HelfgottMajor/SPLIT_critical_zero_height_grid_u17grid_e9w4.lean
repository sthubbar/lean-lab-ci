import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid_u17q1_e9w4
import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid_u17q24_e9w4
import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid_u17low_e9w4
import LeanLab.HelfgottMajor.DecompF8864

/-! Assembly of the conductor 17 upper grid bound from four quarter certificates. -/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

private theorem ne_one_of_isPrimitive17_e9w4 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  subst h
  have hc : (1 : DirichletCharacter ℂ 17).conductor = 17 := hχ
  rw [DirichletCharacter.conductor_one] at hc
  norm_num at hc

private theorem mod17_units_generated_e9w4 :
    ∃ w : (ZMod 17)ˣ, ((w : ZMod 17) = 3) ∧
      ∀ u : (ZMod 17)ˣ, ∃ j : ℕ, j < 16 ∧ u = w ^ j := by
  refine ⟨⟨3, 6, by decide, by decide⟩, rfl, ?_⟩
  intro u
  have h : ∀ v : (ZMod 17)ˣ, v ∈ (Finset.range 16).image
      (fun j : ℕ => (⟨3, 6, by decide, by decide⟩ : (ZMod 17)ˣ) ^ j) := by
    decide
  obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp (h u)
  exact ⟨j, Finset.mem_range.mp hj, hju.symm⟩

private theorem eq_one_of_apply_three_eq_one_e9w4 (χ : DirichletCharacter ℂ 17)
    (h : χ 3 = 1) : χ = 1 := by
  obtain ⟨w, hw, hgen⟩ := mod17_units_generated_e9w4
  refine MulChar.ext (fun u => ?_)
  obtain ⟨j, -, rfl⟩ := hgen u
  have hval : ((w ^ j : (ZMod 17)ˣ) : ZMod 17) = (3 : ZMod 17) ^ j := by
    rw [Units.val_pow_eq_pow_val, hw]
  rw [hval, map_pow, h, one_pow, ← hval]
  exact (MulChar.one_apply_coe _).symm

private theorem primitive_chars_mod17_enum_e9w4 (χ : DirichletCharacter ℂ 17)
    (hχ : χ.IsPrimitive) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 15 ∧ χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16) := by
  have hne : χ ≠ 1 := ne_one_of_isPrimitive17_e9w4 χ hχ
  have h3 : χ 3 ≠ 1 := fun h => hne (eq_one_of_apply_three_eq_one_e9w4 χ h)
  have h16 : (χ 3) ^ 16 = 1 := by
    rw [← map_pow, show (3 : ZMod 17) ^ 16 = 1 from by decide, MulChar.map_one]
  have hp : IsPrimitiveRoot (exp (2 * Real.pi * I * ((1 : ℕ) / 16))) 16 :=
    Complex.isPrimitiveRoot_exp_of_coprime 1 16 (by norm_num) (by norm_num)
  obtain ⟨a, ha, hza⟩ := hp.eq_pow_of_pow_eq_one h16
  refine ⟨a, ?_, by omega, ?_⟩
  · rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      simp at hza
      exact absurd hza.symm h3
    · exact hpos
  · rw [← hza, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- Conductor 17 upper grid bound, assembled from the four quarters. -/
theorem seventeen_grid_upper_cert_e9w4 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  obtain ⟨a, ha1, ha2, hχval⟩ := primitive_chars_mod17_enum_e9w4 χ hχ
  by_cases h1 : k < 25
  · exact grid_bound_n20_q1_e9w4 a k ha1 ha2 h1 χ hχval
  · by_cases h2 : k < 50
    · exact seventeen_grid_upper_q2_e9w4 a k ha1 ha2 (by omega) h2 χ hχval
    · by_cases h3 : k < 75
      · exact lfunction_grid_bound_third_quarter_by_index_F8864 a k ha1 ha2 (by omega) h3 χ hχval
      · exact seventeen_grid_upper_q4_e9w4 a k ha1 ha2 (by omega) (by omega) χ hχval

/-- Conductor 17 lower grid bound. -/
theorem seventeen_grid_lower_cert_e9w4 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : k < 64) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (763 / 256000)⟩‖ := by
  subst hq
  obtain ⟨a, ha1, ha2, hχval⟩ := primitive_chars_mod17_enum_e9w4 χ hχ
  exact grid_bound_n20_low_e9w4 a k ha1 ha2 hk χ hχval

end LeanLab.HelfgottMajor.B1129S3_czh
