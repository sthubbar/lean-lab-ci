/-
Split of the sealed OPEN leaf `LEAF_huxley_short_low_h` in
`LeanLab.KumchevLiu2007.SPLIT_LEAF_huxley_log_form` into three subrange
estimates for the centered Chebyshev psi difference, cut at h = x^(2/3) and
h = x^(17/24).  The statement is kept verbatim in
`LEAF_huxley_short_low_h_split`, proved from the three leaves below with no
hole of its own and without using the original declaration.  No existing
declaration is changed and no new definition is added.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_huxley_log_form

namespace LeanLab.KumchevLiu2007.F11632

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

open LeanLab.KumchevLiu2007.Task556a

/-- LEAF: Step 1, the bottom subrange of the short length range.  For every
0 < δ < 1/6 and A > 0 there are C_H > 0 and x_H ≥ 2 such that whenever
x ≥ x_H and x^(7/12 + δ) ≤ h ≤ x^(2/3), the centered Chebyshev psi difference
over [x, x+h] is at most C_H * h * (log x)^(-A).  This is the leftmost part
of the short length range, cut at h = x^(2/3). -/
theorem LEAF_huxley_short_low_h_low (δ A : ℝ) (hδ : 0 < δ) (hδ6 : δ < 1 / 6)
    (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x ^ (2 / 3 : ℝ) →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 2, the middle subrange of the short length range.  For every
A > 0 there are C_H > 0 and x_H ≥ 2 such that whenever x ≥ x_H and
x^(2/3) ≤ h ≤ x^(17/24), the centered Chebyshev psi difference over [x, x+h]
is at most C_H * h * (log x)^(-A).  This is the middle part of the short
length range, between h = x^(2/3) and h = x^(17/24). -/
theorem LEAF_huxley_short_low_h_mid (A : ℝ) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (2 / 3 : ℝ) ≤ h → h ≤ x ^ (17 / 24 : ℝ) →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 3, the top subrange of the short length range.  For every
A > 0 there are C_H > 0 and x_H ≥ 2 such that whenever x ≥ x_H and
x^(17/24) ≤ h ≤ x^(3/4), the centered Chebyshev psi difference over [x, x+h]
is at most C_H * h * (log x)^(-A).  This is the rightmost part of the short
length range, ending at h = x^(3/4). -/
theorem LEAF_huxley_short_low_h_high (A : ℝ) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (17 / 24 : ℝ) ≤ h → h ≤ x ^ (3 / 4 : ℝ) →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  sorry

/-- Exact statement of the sealed leaf, assembled from the three subrange
estimates above with no hole of its own and without using the original
declaration. -/
theorem LEAF_huxley_short_low_h_split (δ A : ℝ) (hδ : 0 < δ) (hδ6 : δ < 1 / 6)
    (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x ^ (3 / 4 : ℝ) →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  obtain ⟨C1, x1, hC1, hx1, hb1⟩ := LEAF_huxley_short_low_h_low δ A hδ hδ6 hA
  obtain ⟨C2, x2, hC2, hx2, hb2⟩ := LEAF_huxley_short_low_h_mid A hA
  obtain ⟨C3, x3, hC3, hx3, hb3⟩ := LEAF_huxley_short_low_h_high A hA
  refine ⟨max (max C1 C2) C3, max (max x1 x2) x3, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hC1 ((le_max_left C1 C2).trans (le_max_left _ _))
  · exact hx1.trans ((le_max_left x1 x2).trans (le_max_left _ _))
  intro x h hx hl hh
  rcases max_le_iff.mp hx with ⟨hx12, hx3'⟩
  rcases max_le_iff.mp hx12 with ⟨hx1', hx2'⟩
  have hx2le : (2 : ℝ) ≤ x := hx1.trans hx1'
  have hx1le : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hh0 : (0 : ℝ) ≤ h := le_trans (Real.rpow_nonneg hx0.le _) hl
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1le
  have hpow0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0 _
  have hC1le : C1 ≤ max (max C1 C2) C3 :=
    (le_max_left C1 C2).trans (le_max_left _ _)
  have hC2le : C2 ≤ max (max C1 C2) C3 :=
    (le_max_right C1 C2).trans (le_max_left _ _)
  have hC3le : C3 ≤ max (max C1 C2) C3 := le_max_right _ _
  by_cases hlow : h ≤ x ^ (2 / 3 : ℝ)
  · have hb := hb1 x h hx1' hl hlow
    have h1 : C1 * h ≤ max (max C1 C2) C3 * h :=
      mul_le_mul_of_nonneg_right hC1le hh0
    exact hb.trans (mul_le_mul_of_nonneg_right h1 hpow0)
  · have h23 : x ^ (2 / 3 : ℝ) ≤ h := le_of_lt (lt_of_not_ge hlow)
    by_cases hmid : h ≤ x ^ (17 / 24 : ℝ)
    · have hb := hb2 x h hx2' h23 hmid
      have h2 : C2 * h ≤ max (max C1 C2) C3 * h :=
        mul_le_mul_of_nonneg_right hC2le hh0
      exact hb.trans (mul_le_mul_of_nonneg_right h2 hpow0)
    · have h1724 : x ^ (17 / 24 : ℝ) ≤ h := le_of_lt (lt_of_not_ge hmid)
      have hb := hb3 x h hx3' h1724 hh
      have h3 : C3 * h ≤ max (max C1 C2) C3 * h :=
        mul_le_mul_of_nonneg_right hC3le hh0
      exact hb.trans (mul_le_mul_of_nonneg_right h3 hpow0)

end LeanLab.KumchevLiu2007.F11632
