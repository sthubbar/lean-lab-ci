import LeanLab.LanguascoPintzZaccagnini2007.PintzGaussSize758

/-!
Pintz 2018 pages 7 and 8, displays 2.1 to 2.3.
Comparison of the native series with the normalized Gauss coefficient framework.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open LeanLab.BhowmikGrimmelt2026
open scoped Classical

/-- The finite coefficient in Pintz display 2.2 is the normalized Gauss coefficient
at the negative target frequency. -/
theorem pintz_coefficient_eq_aq900 {r s q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) (m : ℤ) :
    pintzCterm1129 χ ψ q m = Aq χ ψ (-m) q := by
  unfold pintzCterm1129 Aq
  split_ifs
  · simp only [pintzCsum_eq_cChi758, tauConj_eq_cChi_inv436, map_inv]
    ring
  · rfl


/-- For the positive levels in Pintz display 2.3, dropping the zero modulus term gives
the generalized singular series used by the Gauss coefficient framework. -/
theorem pintz_series_eq_genSing900 {r s n : ℕ} (hr : 0 < r) (hs : 0 < s) (hn : 1 ≤ n)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :
    pintzSing1129 χ ψ n = genSing χ ψ (-(n : ℤ)) := by
  have hsum := (pintz_cTerm_absolutely_summable758 hr hs χ ψ hn).of_norm
  unfold pintzSing1129 genSing
  rw [hsum.tsum_eq_zero_add, show pintzCterm1129 χ ψ 0 n = 0 by simp [pintzCterm1129], zero_add]
  exact tsum_congr fun q => pintz_coefficient_eq_aq900 χ ψ n

#print axioms pintz_coefficient_eq_aq900
#print axioms pintz_series_eq_genSing900

end LeanLab.LPZ2007
