/-
Split of the sealed OPEN leaf `LEAF_huxley_medium_h` in
`LeanLab.KumchevLiu2007.SPLIT_LEAF_huxley_log_form`.  The statement is kept
verbatim in `LEAF_huxley_medium_h_split`, proved from three leaves below with
no sorry of its own.  The leaves separate the medium length range
x^(3/4) ≤ h and h (log x)^2 ≤ x into three adjacent subranges of h, cutting
at h = x^(4/5) and h = x^(9/10).  No existing declaration is changed and no
new definition is added.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_huxley_log_form

namespace LeanLab.KumchevLiu2007.F11632

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

open LeanLab.KumchevLiu2007.Task556a

/-- LEAF: Step 1, the lower part of the medium length range.  For every
A > 0 there are C_H > 0 and x_H ≥ 2 such that whenever x ≥ x_H,
x^(3/4) ≤ h ≤ x^(4/5), h * (log x)^(2 : ℝ) ≤ x and h ≤ x, the centered
Chebyshev psi difference over [x, x+h] is at most
C_H * h * (log x)^(-A). -/
theorem LEAF_huxley_medium_h_low (A : ℝ) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (3 / 4 : ℝ) ≤ h →
        h ≤ x ^ (4 / 5 : ℝ) →
        h * Real.log x ^ (2 : ℝ) ≤ x → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
          C_H * h * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 2, the middle part of the medium length range.  For every
A > 0 there are C_H > 0 and x_H ≥ 2 such that whenever x ≥ x_H,
x^(4/5) ≤ h ≤ x^(9/10), h * (log x)^(2 : ℝ) ≤ x and h ≤ x, the centered
Chebyshev psi difference over [x, x+h] is at most
C_H * h * (log x)^(-A). -/
theorem LEAF_huxley_medium_h_mid (A : ℝ) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (4 / 5 : ℝ) ≤ h →
        h ≤ x ^ (9 / 10 : ℝ) →
        h * Real.log x ^ (2 : ℝ) ≤ x → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
          C_H * h * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 3, the upper part of the medium length range.  For every
A > 0 there are C_H > 0 and x_H ≥ 2 such that whenever x ≥ x_H,
x^(9/10) ≤ h, h * (log x)^(2 : ℝ) ≤ x and h ≤ x, the centered
Chebyshev psi difference over [x, x+h] is at most
C_H * h * (log x)^(-A). -/
theorem LEAF_huxley_medium_h_high (A : ℝ) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (9 / 10 : ℝ) ≤ h →
        h * Real.log x ^ (2 : ℝ) ≤ x → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
          C_H * h * Real.log x ^ (-A) := by
  sorry

/-- Exact sealed statement, assembled from the three subrange estimates
above with no sorry of its own and without using the target theorem. -/
theorem LEAF_huxley_medium_h_split (A : ℝ) (hA : 0 < A) : ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧ ∀ (x h : ℝ), x_H ≤ x → x ^ (3 / 4 : ℝ) ≤ h → h * Real.log x ^ (2 : ℝ) ≤ x → h ≤ x → |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  obtain ⟨C_low, x_low, hClow, hxlow, hlow⟩ := LEAF_huxley_medium_h_low A hA
  obtain ⟨C_mid, x_mid, hCmid, hxmid, hmid⟩ := LEAF_huxley_medium_h_mid A hA
  obtain ⟨C_high, x_high, hChigh, hxhigh, hhigh⟩ := LEAF_huxley_medium_h_high A hA
  refine ⟨max (max C_low C_mid) C_high,
    max (max x_low x_mid) x_high, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hClow
      ((le_max_left C_low C_mid).trans (le_max_left _ _))
  · exact hxlow.trans ((le_max_left x_low x_mid).trans (le_max_left _ _))
  intro x h hx hx34 hmed hhx
  rcases max_le_iff.mp hx with ⟨hxLM, hxhigh'⟩
  rcases max_le_iff.mp hxLM with ⟨hxlow', hxmid'⟩
  have hx2 : (2 : ℝ) ≤ x := hxlow.trans hxlow'
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow_nonneg : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog_nonneg _
  have hh0 : 0 ≤ h := le_trans (Real.rpow_nonneg hx0.le _) hx34
  by_cases h4 : h ≤ x ^ (4 / 5 : ℝ)
  · have hb := hlow x h hxlow' hx34 h4 hmed hhx
    have hC : C_low ≤ max (max C_low C_mid) C_high :=
      (le_max_left C_low C_mid).trans (le_max_left _ _)
    have hCh : C_low * h ≤ max (max C_low C_mid) C_high * h :=
      mul_le_mul_of_nonneg_right hC hh0
    exact hb.trans (mul_le_mul_of_nonneg_right hCh hpow_nonneg)
  · have h4le : x ^ (4 / 5 : ℝ) ≤ h := le_of_lt (lt_of_not_ge h4)
    by_cases h9 : h ≤ x ^ (9 / 10 : ℝ)
    · have hb := hmid x h hxmid' h4le h9 hmed hhx
      have hC : C_mid ≤ max (max C_low C_mid) C_high :=
        (le_max_right C_low C_mid).trans (le_max_left _ _)
      have hCh : C_mid * h ≤ max (max C_low C_mid) C_high * h :=
        mul_le_mul_of_nonneg_right hC hh0
      exact hb.trans (mul_le_mul_of_nonneg_right hCh hpow_nonneg)
    · have h9le : x ^ (9 / 10 : ℝ) ≤ h := le_of_lt (lt_of_not_ge h9)
      have hb := hhigh x h hxhigh' h9le hmed hhx
      have hC : C_high ≤ max (max C_low C_mid) C_high := le_max_right _ _
      have hCh : C_high * h ≤ max (max C_low C_mid) C_high * h :=
        mul_le_mul_of_nonneg_right hC hh0
      exact hb.trans (mul_le_mul_of_nonneg_right hCh hpow_nonneg)

end LeanLab.KumchevLiu2007.F11632

#print axioms LeanLab.KumchevLiu2007.F11632.LEAF_huxley_medium_h_split
