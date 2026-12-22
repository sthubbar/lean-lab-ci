/-
Teräväinen, Section 10.3, page 40.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Amenable

namespace LeanLab.Teravainen2016

/-- The linear sieve congruences in display 10.9 become one reduced
residue class after removing the common divisor. -/
theorem linear_major_arc_residue {K b d : ℤ} (hK : 0 < K) (hKd : IsCoprime K d) :
    let δ : ℤ := Int.gcd (b - 1) K
    ∃ c : ℤ, IsCoprime c ((K / δ) * d) ∧ ∀ z : ℤ,
      (δ * z ≡ -1 [ZMOD d] ∧ δ * z ≡ b - 1 [ZMOD K]) ↔
        z ≡ c [ZMOD (K / δ) * d] := by
  let δ : ℤ := Int.gcd (b - 1) K
  let K' := K / δ
  let b' := (b - 1) / δ
  have hg := Int.gcd_pos_of_ne_zero_right (b - 1) hK.ne'
  have hδ : δ ≠ 0 := by
    dsimp [δ]
    exact_mod_cast hg.ne'
  have hδK : δ ∣ K := Int.gcd_dvd_right _ _
  have hδb : δ ∣ b - 1 := Int.gcd_dvd_left _ _
  have hKK : δ * K' = K := by rw [mul_comm]; exact Int.ediv_mul_cancel hδK
  have hbb : δ * b' = b - 1 := by rw [mul_comm]; exact Int.ediv_mul_cancel hδb
  have hprod : IsCoprime (δ * K') d := hKK.symm ▸ hKd
  have hδd := hprod.of_mul_left_left
  have hK'd := hprod.of_mul_left_right
  have hbK' : IsCoprime b' K' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact Int.gcd_div_gcd_div_gcd hg
  obtain ⟨u, v, huv⟩ := hprod.of_mul_left_left
  have hu : δ * (-u) ≡ -1 [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-v, by linear_combination huv⟩
  have hucop : IsCoprime (-u) d := ⟨-δ, v, by linear_combination huv⟩
  obtain ⟨c, hcK, hcD⟩ := crt2 hK'd b' (-u)
  have hcCopK : IsCoprime c K' := by
    obtain ⟨k, hk⟩ := hcK.symm.dvd
    rw [show c = b' + k * K' by linear_combination hk]
    exact hbK'.add_mul_right_left _
  have hcCopD : IsCoprime c d := by
    obtain ⟨k, hk⟩ := hcD.symm.dvd
    rw [show c = -u + k * d by linear_combination hk]
    exact hucop.add_mul_right_left _
  have hcancel (z z' : ℤ) : (δ * z ≡ δ * z' [ZMOD d]) ↔ z ≡ z' [ZMOD d] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, ← mul_sub, mul_comm δ]
    exact hδd.symm.dvd_mul_right_iff
  refine ⟨c, hcCopK.mul_right hcCopD, fun z => ?_⟩
  change (δ * z ≡ -1 [ZMOD d] ∧ δ * z ≡ b - 1 [ZMOD K]) ↔ z ≡ c [ZMOD K' * d]
  constructor
  · rintro ⟨hzD, hzK⟩
    have h1 : z ≡ b' [ZMOD K'] := (Int.ModEq.mul_left_cancel_iff' hδ).mp
      (by rwa [hKK, hbb])
    have h2 : z ≡ -u [ZMOD d] := (hcancel _ _).mp (hzD.trans hu.symm)
    exact Int.modEq_of_dvd (hK'd.mul_dvd (h1.trans hcK.symm).dvd (h2.trans hcD.symm).dvd)
  · intro hz
    have h1 := (Int.ModEq.of_mul_right d hz).trans hcK
    have h2 := (Int.ModEq.of_mul_left K' hz).trans hcD
    refine ⟨((hcancel _ _).mpr h2).trans hu, ?_⟩
    have h3 := h1.mul_left' (c := δ)
    rwa [hKK, hbb] at h3

#print axioms linear_major_arc_residue

end LeanLab.Teravainen2016
