import LeanLab.BHP1997.SPLIT_leaf_bounded_height_nonprincipal

open Classical Complex Finset
open scoped ComplexConjugate

namespace LeanLab.BHP1997.UnitWindow918

private theorem chi4_zero_ne_one_k7q2 :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) ≠ 1 := by
  intro h
  have hval : (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4)
      ((3 : ℕ) : ZMod 4) = -1 := by
    change ((ZMod.χ₄ ((3 : ℕ) : ZMod 4) : ℤ) : ℂ) = -1
    rw [ZMod.χ₄_nat_three_mod_four (by norm_num)]
    norm_num
  rw [h] at hval
  have hu : IsUnit (((3 : ℕ) : ZMod 4)) := by
    rw [ZMod.isUnit_iff_coprime]; norm_num
  rw [MulChar.one_apply hu] at hval
  norm_num at hval

private theorem chi0_zero_apply_neg_one_k7q2 :
    (DirichletCharacter.changeLevel (dvd_zero 4)
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4))
      (((↑) : ℤ → ZMod 0) (-1)) = -1 := by
  set χ4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  change (DirichletCharacter.changeLevel (m := 0) (dvd_zero 4) χ4)
      (((↑) : ℤ → ZMod 0) (-1)) = -1
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ4 (dvd_zero 4)]
  · show ((ZMod.χ₄ (((↑) : ℤ → ZMod 4) (-1)) : ℤ) : ℂ) = -1
    rw [show ((↑) : ℤ → ZMod 4) (-1) = ((-1 : ℤ) : ZMod 4) from rfl]
    rw [ZMod.χ₄_int_three_mod_four (by norm_num)]
    norm_num
  · norm_num [IsCoprime]

private theorem chi0_zero_ne_one_k7q2 :
    (DirichletCharacter.changeLevel (dvd_zero 4)
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4)) ≠ 1 := by
  intro h
  have hval := chi0_zero_apply_neg_one_k7q2
  rw [h] at hval
  have hu : IsUnit (((↑) : ℤ → ZMod 0) (-1)) := by
    have h1 : IsUnit (-1 : ℤ) := by norm_num
    simpa using h1
  rw [MulChar.one_apply hu] at hval
  norm_num at hval

private theorem chi0_zero_apply_of_ne_pm_one_k7q2 (n : ℤ) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    (DirichletCharacter.changeLevel (dvd_zero 4)
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4))
      (((↑) : ℤ → ZMod 0) n) = 0 := by
  rw [DirichletCharacter.apply_eq_zero_iff]
  intro hcop
  have hnat : Nat.Coprime n.natAbs 0 := (Int.isCoprime_iff_nat_coprime).mp (by simpa using hcop)
  have h1 : n.natAbs = 1 := by simpa using hnat
  rcases Int.natAbs_eq_iff.mp h1 with h | h
  · exact hn1 h
  · exact hnm1 h

theorem not_leaf_nonprincipal_smooth_offdiag : ¬ (type_of% @leaf_nonprincipal_smooth_offdiag) := by
  intro h
  obtain ⟨M, hMpos, hbound⟩ := h (c1 := (1/2 : ℝ)) (c2 := (1 : ℝ)) (by norm_num) (by norm_num)
  set χ4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  set χ0 : DirichletCharacter ℂ 0 := DirichletCharacter.changeLevel (dvd_zero 4) χ4
  have hχne : χ0 ≠ 1 := chi0_zero_ne_one_k7q2
  have hb := hbound 0 (F := 2) (by norm_num) χ0 hχne 0 (by norm_num)
  simp only [Real.sqrt_zero, mul_zero] at hb
  have hsum_val : (∑' n : ℤ,
          (((max 0 (min 1 (min (((((1 : ℤ) * n : ℤ) : ℝ) / (2 : ℝ) - ((1 / 2 : ℝ)) / 2) / (((1 / 2 : ℝ)) / 2))
             ((2 * ((1 : ℝ)) - ((((1 : ℤ) * n : ℤ) : ℝ)) / (2 : ℝ)) / ((1 : ℝ))))) : ℝ) : ℂ) *
               Complex.exp (-((0 : ℝ) : ℂ) * Complex.I)) *
          χ0 (((↑) : ℤ → ZMod 0) n)) =
      (          (((max 0 (min 1 (min (((((1 : ℤ) * (1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) - ((1 / 2 : ℝ)) / 2) / (((1 / 2 : ℝ)) / 2))
             ((2 * ((1 : ℝ)) - ((((1 : ℤ) * (1 : ℤ) : ℤ) : ℝ)) / (2 : ℝ)) / ((1 : ℝ))))) : ℝ) : ℂ) *
               Complex.exp (-((0 : ℝ) : ℂ) * Complex.I)) *
          χ0 (((↑) : ℤ → ZMod 0) (1 : ℤ))) := by
    apply tsum_eq_single (1 : ℤ)
    intro n hn
    by_cases hpos : n = -1
    · subst hpos
      have hw : max 0 (min 1 (min (((((1 : ℤ) * (-1) : ℤ) : ℝ) / (2 : ℝ) - ((1 / 2 : ℝ)) / 2) / (((1 / 2 : ℝ)) / 2))
        ((2 * ((1 : ℝ)) - ((((1 : ℤ) * (-1) : ℤ) : ℝ)) / (2 : ℝ)) / ((1 : ℝ))))) = 0 := by
        norm_num
      rw [hw]; simp
    · have hzero := chi0_zero_apply_of_ne_pm_one_k7q2 n hn hpos
      rw [hzero]; simp
  have hvalres : ‖∑' n : ℤ,
          (((max 0 (min 1 (min (((((1 : ℤ) * n : ℤ) : ℝ) / (2 : ℝ) - ((1 / 2 : ℝ)) / 2) / (((1 / 2 : ℝ)) / 2))
             ((2 * ((1 : ℝ)) - ((((1 : ℤ) * n : ℤ) : ℝ)) / (2 : ℝ)) / ((1 : ℝ))))) : ℝ) : ℂ) *
               Complex.exp (-((0 : ℝ) : ℂ) * Complex.I)) *
          χ0 (((↑) : ℤ → ZMod 0) n)‖ = 1 := by
    rw [hsum_val]
    have hw1 : max 0 (min 1 (min (((((1 : ℤ) * (1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) - ((1 / 2 : ℝ)) / 2) / (((1 / 2 : ℝ)) / 2))
      ((2 * ((1 : ℝ)) - ((((1 : ℤ) * (1 : ℤ) : ℤ) : ℝ)) / (2 : ℝ)) / ((1 : ℝ))))) = 1 := by norm_num
    have hχ1 : χ0 (((↑) : ℤ → ZMod 0) (1 : ℤ)) = 1 := by
      have h1 : (((↑) : ℤ → ZMod 0) (1 : ℤ)) = (1 : ZMod 0) := by simp
      rw [h1]
      exact MulChar.map_one χ0
    simp
    norm_num
  rw [hvalres] at hb
  norm_num at hb

end LeanLab.BHP1997.UnitWindow918
