import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid

/-!
# Split of the third-quarter grid bound by index, FREE-nv-10 task8864

The target is a finite collection of certified lower bounds for Dirichlet L-function norms.
There are fifteen character indices and twenty-five height indices. This split groups the
height indices into five consecutive blocks of five. Each leaf therefore concerns seventy-five
pointwise certificates instead of the original three hundred seventy-five. The assembly only
selects the block containing the given height index.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set Real

variable {q : ℕ} [NeZero q]

/-- The value of a primitive root modulo 17 determines a primitive character modulo 17.
This is the character enumeration input shared by all five leaves. -/
private theorem isPrimitive_of_char_three {a : ℕ} {χ : DirichletCharacter ℂ 17} (ha1 : 1 ≤ a)
    (ha2 : a ≤ 15) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) : χ.IsPrimitive := by
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * I / 16)) 16 := by
    rw [div_eq_mul_inv]
    simpa using Complex.isPrimitiveRoot_exp_of_coprime 1 16 (by norm_num) (by norm_num)
  have hshift : (Complex.exp (2 * Real.pi * I / 16)) ^ a
      = Complex.exp (2 * Real.pi * I * (a : ℂ) / 16) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hne_root : (Complex.exp (2 * Real.pi * I / 16)) ^ a ≠ 1 := by
    intro hpow
    have hdvd : 16 ∣ a := (hroot.pow_eq_one_iff_dvd a).mp hpow
    have hge : 16 ≤ a := Nat.le_of_dvd (by omega) hdvd
    omega
  have hne : χ ≠ 1 := by
    intro hχ1
    have hcoe : (↑(ZMod.unitOfCoprime 3 (by decide) : (ZMod 17)ˣ) : ZMod 17) = 3 := by
      rw [ZMod.coe_unitOfCoprime]
      norm_num
    have h3 : χ 3 = 1 := by
      rw [← hcoe]
      exact (MulChar.eq_one_iff.mp hχ1) _
    exact hne_root (by rw [hshift, ← hχval, h3])
  have hdvdc : χ.conductor ∣ 17 := DirichletCharacter.conductor_dvd_level χ
  have hcond : χ.conductor = 17 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hdvdc with h1 | h17
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hne
    · exact h17
  rw [DirichletCharacter.isPrimitive_def]
  exact hcond

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `50 ≤ k < 55`. These are the first seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_50_55_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 50 ≤ k) (hk' : k < 55)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have h :
      8 / 1000 ≤
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
    have hprim : χ.IsPrimitive := isPrimitive_of_char_three ha1 ha2 hχval
    exact seventeen_grid_upper χ hprim rfl k (by omega)
  exact h

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `55 ≤ k < 60`. These are the second seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_55_60_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 55 ≤ k) (hk' : k < 60)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have h :
      8 / 1000 ≤
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
    sorry
  exact h

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `60 ≤ k < 65`. These are the third seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_60_65_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 60 ≤ k) (hk' : k < 65)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have h :
      8 / 1000 ≤
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
    sorry
  exact h

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `65 ≤ k < 70`. These are the fourth seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_65_70_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 65 ≤ k) (hk' : k < 70)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have h :
      8 / 1000 ≤
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
    sorry
  exact h

/-- LEAF. The numerical grid lower bound for character indices `1 ≤ a ≤ 15` and height
indices `70 ≤ k < 75`. These are the last seventy-five pointwise estimates of the split. -/
theorem lfunction_grid_bound_third_quarter_70_75_F8864 (a k : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 70 ≤ k) (hk' : k < 75)
    (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have h :
      8 / 1000 ≤
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
    sorry
  exact h

/-- Assembly of the third-quarter grid bound by character and height index. The proof selects
one of five consecutive blocks of five height indices and applies its numerical leaf. -/
theorem lfunction_grid_bound_third_quarter_by_index_F8864 (a k : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hk : 50 ≤ k) (hk' : k < 75) (χ : DirichletCharacter ℂ 17) (hχval : χ 3 = exp (2 * Real.pi * I * (a : ℂ) / 16)) : 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  by_cases h55 : k < 55
  · exact lfunction_grid_bound_third_quarter_50_55_F8864 a k ha1 ha2 hk h55 χ hχval
  · by_cases h60 : k < 60
    · exact lfunction_grid_bound_third_quarter_55_60_F8864 a k ha1 ha2 (by omega) h60 χ hχval
    · by_cases h65 : k < 65
      · exact lfunction_grid_bound_third_quarter_60_65_F8864 a k ha1 ha2 (by omega) h65 χ hχval
      · by_cases h70 : k < 70
        · exact lfunction_grid_bound_third_quarter_65_70_F8864 a k ha1 ha2 (by omega) h70 χ hχval
        · exact lfunction_grid_bound_third_quarter_70_75_F8864 a k ha1 ha2 (by omega) hk' χ hχval

end LeanLab.HelfgottMajor.B1129S3_czh

#print axioms LeanLab.HelfgottMajor.B1129S3_czh.lfunction_grid_bound_third_quarter_50_55_F8864
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.isPrimitive_of_char_three
