import LeanLab.LanguascoPintzZaccagnini2007.PintzGauss758
import LeanLab.BhowmikGrimmelt2026.Decomp443a

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, page 11 display 4.3 and page 20
display 7.13. The conductor divisibility condition and Gauss norm bound for
the base coefficient.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open DirichletCharacter LeanLab.BhowmikGrimmelt2026

/-- Pintz page 7 display 2.1. The two lab definitions of the complete
character sum agree through the standard Gauss representation. -/
theorem pintzCsum_eq_cChi758 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (m : ℤ) : pintzCsum1129 χ m = cChi χ m := by
  rw [pintzCsum_eq_gaussSum758, cChi_int_gauss436]

/-- Pintz page 20 display 7.13. At the least common multiple of two
positive levels, a nonzero term satisfies the product conductor condition.
The norm is bounded by the square roots of the three conductors at the
corresponding totient scale. -/
theorem pintz_base_term_gauss_bound758 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (n : ℕ) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
    (¬ χ.conductor ∣ Q → pintzCterm1129 χ₁ χ₂ q (n : ℤ) = 0) ∧
      ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤
        Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt χ.conductor /
          ((q.totient : ℝ) * (Q.totient : ℝ)) := by
  dsimp only
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
    changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hq' : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have : NeZero r₁ := ⟨hr₁.ne'⟩
  have : NeZero r₂ := ⟨hr₂.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hc : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hvanish (h : ¬ χ.conductor ∣ Q) : cChi χ (-(n : ℤ)) = 0 := by
    have hz := twisted_fiber_vanish436 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      χ.conductor_dvd_level (-(n : ℤ)) (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using h)
    simpa only [changeLevel_primitiveCharacter] using hz
  have hid : pintzCterm1129 χ₁ χ₂ q (n : ℤ) =
      ((q.totient : ℂ) ^ 2)⁻¹ * cChi χ (-(n : ℤ)) *
        tauConj (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁) *
        tauConj (changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂) := by
    unfold pintzCterm1129
    rw [dite_eq_left ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩]
    simp only [pintzCsum_eq_cChi758, tauConj_eq_cChi_inv436, map_inv, χ]
  refine ⟨fun h => by rw [hid, hvanish h, mul_zero, zero_mul, zero_mul], ?_⟩
  by_cases hd : χ.conductor ∣ Q
  · have hbound := twisted_fiber_bound_supply443 χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive χ.conductor_dvd_level (-(n : ℤ))
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hd)
    rw [changeLevel_primitiveCharacter, Int.natAbs_neg, Int.natAbs_natCast] at hbound
    have htot : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
    have htot' : (0 : ℝ) < Nat.totient Q := by exact_mod_cast Nat.totient_pos.mpr hq'
    change ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤
      Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt χ.conductor / ((q.totient : ℝ) * (Q.totient : ℝ))
    rw [hid]
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (((q.totient : ℝ) ^ 2)⁻¹ *
          ((q.totient : ℝ) / Q.totient * Real.sqrt χ.conductor)) *
          Real.sqrt r₁ * Real.sqrt r₂ := by
        gcongr
        · exact tau_lift_bound443 χ₁ (Nat.dvd_lcm_left _ _)
        · exact tau_lift_bound443 χ₂ (Nat.dvd_lcm_right _ _)
      _ = _ := by
        field_simp [htot.ne', htot'.ne']
  · rw [hid, hvanish hd, mul_zero, zero_mul, zero_mul, norm_zero]
    positivity

end LeanLab.LPZ2007
