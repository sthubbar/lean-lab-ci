import LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (Itilde twistedSing)

/-- P0082 pages 359 and 364, displays 13 and 21. A nonnegative twisted
series or a zero gap of size log two over log m gives a fixed half margin
in the empty product case. AI wrote the Lean code. Goldbach is open. -/
theorem signed_half_of_nonnegative_or_gap (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (β P : ℝ) (m : ℤ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : 1 ≤ m) (he : Even m)
    (hempty : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m)
    (hgood : 0 ≤ twistedSing χ m ∨ Real.log 2 ≤ (1 - β) * Real.log m) :
    -((m : ℝ) * singSeries m / 2) ≤ Itilde β P m * twistedSing χ m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : (0 : ℤ) < m)
  have hS := DQDisplay21P0082.singSeries_nonneg m
  have hSt := DQCaseIIdSplit.leaf_tildeS_le_of_empty r χ m hm he hempty
  rw [CaseIIdFromLemma3.tildeS_eq_twistedSing] at hSt
  have hI := DQCaseIIdSplit.tildeI_bounds β P m hβ0 hβ1 hm
  rw [CaseIIdFromLemma3.tildeI_eq_Itilde] at hI
  rcases hgood with hsign | hgap
  · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg hI.1 hsign)
  · have hexp := Real.exp_le_exp.mpr (neg_le_neg hgap)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : 0 < (2 : ℝ))] at hexp
    have hp : (m : ℝ) ^ β ≤ (m : ℝ) / 2 := by
      rw [Real.rpow_def_of_pos hmpos, show Real.log m * β =
        Real.log m + -((1 - β) * Real.log m) by ring, Real.exp_add, Real.exp_log hmpos]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hexp hmpos.le
    have hlow := mul_le_mul_of_nonneg_left (abs_le.mp hSt).1 hI.1
    have hprod := mul_le_mul_of_nonneg_right (hI.2.trans hp) hS
    linarith only [hlow, hprod]

/-- P0082 page 364, first display in case ii d. The signed main term
retains the factor one minus beta times log P even when the two terms
have opposite signs. The constant here is exp of minus a. -/
theorem empty_product_main_relative (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (a β P : ℝ) (m : ℤ) (hP : 1 < P) (hPm : P ≤ m) (hm : 1 ≤ m) (he : Even m)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcut : 1 - a / Real.log P ≤ β)
    (hempty : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) :
    singSeries m * ((m : ℝ) * ((1 - β) * Real.log P) * Real.exp (-a)) ≤
      (m : ℝ) * singSeries m + Itilde β P m * twistedSing χ m := by
  have hmpos : (0 : ℝ) < m := by linarith
  have hL := Real.log_pos hP
  have hscaled : (1 - β) * Real.log P ≤ a := (le_div_iff₀ hL).1 (by linarith)
  have hgap := DQCaseIIdSplit.gap_lower m β (Real.log P) a hmpos hL
    (Real.log_le_log (by linarith) hPm) hβ1 hscaled
  have hI := DQCaseIIdSplit.tildeI_bounds β P m hβ0 hβ1.le hm
  have hSt := DQCaseIIdSplit.leaf_tildeS_le_of_empty r χ m hm he hempty
  have hS := DQDisplay21P0082.singSeries_nonneg m
  rw [← CaseIIdFromLemma3.tildeI_eq_Itilde, ← CaseIIdFromLemma3.tildeS_eq_twistedSing]
  exact (mul_le_mul_of_nonneg_left hgap hS).trans
    (DQCaseIIdSplit.main_term_lower _ _ _ _ _ hS hI.1 hI.2 hSt)

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
