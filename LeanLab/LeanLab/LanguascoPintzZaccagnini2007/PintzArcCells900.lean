import LeanLab.LanguascoPintzZaccagnini2007.ElazThm10Bridge1762
import LeanLab.HardyLittlewood1923.CharacterExpansion

/-!
P0045 journal page 773 and Pintz 2018 pages 22 and 32.
The native major arc dissection used by displays 8.2 and 10.4.
The argument follows the cell dissection in SPLIT_Eq25_major_to_R3.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory

/-- Integrating a continuous function over the native major arcs is equivalent to
summing the integrals over their reduced rational cells for twice P squared below X. -/
theorem pintz_integral_major_cells900 {X : ℕ} {P : ℝ}
    (hX : 0 < (X : ℝ)) (hP : 0 < P) (hsep : 2 * P ^ 2 < X)
    (f : ℝ → ℂ) (hf : Continuous f) :
    let A := (Icc 1 ⌊P⌋₊ ×ˢ Icc 1 ⌊P⌋₊).filter fun t : ℕ × ℕ =>
      t.2 ≤ t.1 ∧ t.2.Coprime t.1
    let cell (t : ℕ × ℕ) :=
      Set.Icc (((t.2 : ℝ) - P / X) / t.1) (((t.2 : ℝ) + P / X) / t.1)
    (∫ α in majorArcs131 X P, f α) = ∑ t ∈ A, ∫ α in cell t, f α := by
  intro A cell
  have hcell (q a : ℕ) (hq : 1 ≤ q) :
      Set.Icc ((a : ℝ) / q - 1 / ((q : ℝ) * arcQ131 X P))
        ((a : ℝ) / q + 1 / ((q : ℝ) * arcQ131 X P)) = cell (q, a) := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    have hwidth : 1 / ((q : ℝ) * arcQ131 X P) = P / ((X : ℝ) * q) := by
      unfold arcQ131
      field_simp [hX.ne', hP.ne', hq0]
    rw [hwidth]
    change Set.Icc _ _ = Set.Icc _ _
    rw [show (a : ℝ) / q - P / ((X : ℝ) * q) = (a - P / X) / q by
          field_simp [hX.ne', hq0],
        show (a : ℝ) / q + P / ((X : ℝ) * q) = (a + P / X) / q by
          field_simp [hX.ne', hq0]]
  have hunion : majorArcs131 X P = ⋃ t ∈ A, cell t := by
    ext α
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, a, hq, hqP, ha, hcop, hα⟩
      have hqfloor := Nat.le_floor hqP
      have ⟨ha1, haq⟩ := mem_Icc.mp ha
      refine ⟨(q, a), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨hq, hqfloor⟩, mem_Icc.mpr ⟨ha1, haq.trans hqfloor⟩⟩, haq, hcop⟩, ?_⟩
      rwa [← hcell q a hq]
    · rintro ⟨⟨q, a⟩, ht, hα⟩
      obtain ⟨ht, haq, hcop⟩ := mem_filter.mp ht
      obtain ⟨hqmem, hamem⟩ := mem_product.mp ht
      obtain ⟨hq, hqfloor⟩ := mem_Icc.mp hqmem
      have hqP : (q : ℝ) ≤ P :=
        (show (q : ℝ) ≤ ⌊P⌋₊ by exact_mod_cast hqfloor).trans (Nat.floor_le hP.le)
      refine ⟨q, a, hq, hqP, mem_Icc.mpr ⟨(mem_Icc.mp hamem).1, haq⟩, hcop, ?_⟩
      rwa [hcell q a hq]
  have hdisjoint : Set.PairwiseDisjoint (A : Set (ℕ × ℕ)) cell := by
    rintro ⟨q, a⟩ hqa ⟨r, b⟩ hrb hne
    obtain ⟨hqm, -, hcop⟩ := mem_filter.mp hqa
    obtain ⟨hrm, -, hcop'⟩ := mem_filter.mp hrb
    obtain ⟨hq, hqfloor⟩ := mem_Icc.mp (mem_product.mp hqm).1
    obtain ⟨hr, hrfloor⟩ := mem_Icc.mp (mem_product.mp hrm).1
    have hqP : (q : ℝ) ≤ P :=
      (show (q : ℝ) ≤ ⌊P⌋₊ by exact_mod_cast hqfloor).trans (Nat.floor_le hP.le)
    have hrP : (r : ℝ) ≤ P :=
      (show (r : ℝ) ≤ ⌊P⌋₊ by exact_mod_cast hrfloor).trans (Nat.floor_le hP.le)
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have hsmall : (P / X) * ((q : ℝ) + r) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hX]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hqP hrP) hP.le, hsep]
    apply Set.disjoint_left.mpr
    intro α hα hβ
    have ha := (div_le_iff₀ hqpos).mp hα.1
    have ha' := (le_div_iff₀ hqpos).mp hα.2
    have hb := (div_le_iff₀ hrpos).mp hβ.1
    have hb' := (le_div_iff₀ hrpos).mp hβ.2
    have hab : a * r < b * q + 1 := by
      exact_mod_cast (show (a : ℝ) * r < b * q + 1 by
        nlinarith only [mul_le_mul_of_nonneg_right ha hrpos.le,
          mul_le_mul_of_nonneg_right hb' hqpos.le, hsmall])
    have hba : b * q < a * r + 1 := by
      exact_mod_cast (show (b : ℝ) * q < a * r + 1 by
        nlinarith only [mul_le_mul_of_nonneg_right hb hqpos.le,
          mul_le_mul_of_nonneg_right ha' hrpos.le, hsmall])
    have he : a * r = b * q := by omega
    have hqr : q = r := Nat.dvd_antisymm
      (hcop.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b))
      (hcop'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a))
    have hab' : a = b := Nat.eq_of_mul_eq_mul_right hr (by simpa only [hqr] using he)
    exact hne (Prod.ext hqr hab')
  rw [hunion]
  exact integral_biUnion_finset A (fun _ _ => measurableSet_Icc) hdisjoint
    (fun _ _ => hf.integrableOn_Icc)

/-- Pintz page 16, display 6.1. If the prime cutoff is above the denominator,
the truncated prime sum on a rational arc expands in primitive characters. -/
theorem pintz_prime_arc_expand900 (q : ℕ) [NeZero q] (a X : ℕ) (ε η : ℝ)
    (hq : (q : ℝ) ≤ (X : ℝ) ^ (1 - ε)) :
    elazPrimeSum1762 X ε ((a : ℝ) / q + η) =
      ∑ χ : DirichletCharacter ℂ q,
        (gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod q)) / (q.totient : ℂ)) *
          ∑ m ∈ Icc 1 X, (elazCoeff1762 X ε m : ℂ) *
            χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) * phase131 (m * η) := by
  classical
  unfold elazPrimeSum1762
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m.Prime ∧ (X : ℝ) ^ (1 - ε) < m
  · have hqm : q < m := by exact_mod_cast hq.trans_lt hm.2
    have hcop := hm.1.coprime_iff_not_dvd.mpr
      (fun hd => hqm.not_ge (Nat.le_of_dvd (NeZero.pos q) hd))
    have hu := (ZMod.isUnit_iff_coprime m q).mpr hcop
    have hχ (χ : DirichletCharacter ℂ q) :
        χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) = χ ((m : ZMod q)⁻¹) := by
      have hh := χ⁻¹.primitiveCharacter_apply_of_isCoprime (a := (m : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simp only [Int.cast_natCast] at hh
      rw [hh, MulChar.inv_apply, ← hu.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]
    have hcenter : phase131 ((m : ℝ) * (a / q)) =
        ZMod.stdAddChar.mulShift (a : ZMod q) (m : ZMod q) := by
      rw [AddChar.mulShift_apply, show (a : ZMod q) * m = ((a * m : ℕ) : ℤ) by push_cast; rfl,
        ZMod.stdAddChar_coe]
      unfold phase131
      congr 1
      push_cast
      ring
    have hphase (u v : ℝ) : phase131 (u + v) = phase131 u * phase131 v := by
      unfold phase131
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hchars := LeanLab.HardyLittlewood1923.Task52.additive_character_expansion_div
      (ZMod.stdAddChar.mulShift (a : ZMod q)) hu
    rw [mul_add, hphase, hcenter, hchars]
    simp only [hχ, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · simp [elazCoeff1762, hm]

#print axioms pintz_integral_major_cells900
#print axioms pintz_prime_arc_expand900

end LeanLab.LPZ2007
