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
import LeanLab.Halupczok2012.ShortSWHuxley

namespace LeanLab.KumchevLiu2007.F11632

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

open LeanLab.KumchevLiu2007.Task556a

/-- CONDITIONAL on HuxleyPsiInterval, the cited Huxley short interval
estimate in LeanLab.Halupczok2012.ShortSWHuxley, which the lab has not
formalized.  Given that input, any subrange with x^(3/4) ≤ h ≤ x of the
medium length range follows with arbitrary logarithmic saving: cut
N = x + h and Y = h in psi_interval_of_huxley at epsilon 1/13 and rescale
the logarithm from log (x + h) to log x. -/
private lemma medium_subrange_of_huxley_t12960 (A α : ℝ) (hA : 0 < A)
    (hα34 : (3 / 4 : ℝ) ≤ α)
    (huxley : LeanLab.Halupczok2012.ShortSiegelWalfisz.HuxleyPsiInterval) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ α ≤ h → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
          C_H * h * Real.log x ^ (-A) := by
  obtain ⟨K, hK, hEv⟩ :=
    LeanLab.Halupczok2012.ShortSiegelWalfisz.psi_interval_of_huxley huxley
      (ε := 1 / 13) (P := A) (by norm_num : (0 : ℝ) < 1 / 13) hA
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨K, max (max T (2 ^ 100)) 2, hK, ?_, ?_⟩
  · norm_num
  · intro x h hx hxα hhx
    rcases max_le_iff.mp hx with ⟨hxmax, hx2⟩
    rcases max_le_iff.mp hxmax with ⟨hxT, hx100⟩
    have hx2' : (2 : ℝ) ≤ x := by
      have h2 : (2 : ℝ) ≤ 2 ^ (100 : ℕ) := by norm_num
      exact h2.trans hx100
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hα0 : 0 ≤ x ^ α := Real.rpow_nonneg hx0.le α
    have hh0 : 0 ≤ h := hα0.trans hxα
    -- the power threshold: (2 * x) ^ (7/12 + 1/13) ≤ x ^ (3/4) for x ≥ 2^100
    have hkey : (2 * x) ^ ((7 / 12 : ℝ) + 1 / 13) ≤ x ^ ((3 / 4 : ℝ)) := by
      have he1 : (2 : ℝ) ^ ((7 / 12 : ℝ) + 1 / 13) ≤ (2 : ℝ) ^ ((350 : ℝ) / 39) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hbase : (2 : ℝ) ^ ((100 : ℝ)) ≤ x := by
        rw [Real.rpow_ofNat 2 100]
        exact hx100
      have he2 : ((2 : ℝ) ^ ((100 : ℝ))) ^ ((7 : ℝ) / 78) = (2 : ℝ) ^ ((350 : ℝ) / 39) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) 100 ((7 : ℝ) / 78),
          show (100 : ℝ) * (7 / 78) = 350 / 39 by norm_num]
      have he3 : ((2 : ℝ) ^ ((100 : ℝ))) ^ ((7 : ℝ) / 78) ≤ x ^ ((7 : ℝ) / 78) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 100) hbase
          (by norm_num)
      have hstep4 : x ^ ((7 : ℝ) / 78) * x ^ ((7 / 12 : ℝ) + 1 / 13) =
          x ^ ((3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hx0]
        norm_num
      calc (2 * x) ^ ((7 / 12 : ℝ) + 1 / 13)
          = (2 : ℝ) ^ ((7 / 12 : ℝ) + 1 / 13) * x ^ ((7 / 12 : ℝ) + 1 / 13) :=
            Real.mul_rpow (by norm_num) hx0.le
        _ ≤ x ^ ((7 : ℝ) / 78) * x ^ ((7 / 12 : ℝ) + 1 / 13) :=
            mul_le_mul_of_nonneg_right ((he1.trans he2.symm.le).trans he3)
              (Real.rpow_nonneg hx0.le _)
        _ = x ^ ((3 / 4 : ℝ)) := hstep4
    have hxle2x : x + h ≤ 2 * x := by linarith
    have hthr : (x + h) ^ ((7 / 12 : ℝ) + 1 / 13) ≤ h := by
      have hstep1 : (x + h) ^ ((7 / 12 : ℝ) + 1 / 13) ≤
          (2 * x) ^ ((7 / 12 : ℝ) + 1 / 13) :=
        Real.rpow_le_rpow (by linarith : 0 ≤ x + h) hxle2x (by norm_num)
      calc (x + h) ^ ((7 / 12 : ℝ) + 1 / 13)
          ≤ (2 * x) ^ ((7 / 12 : ℝ) + 1 / 13) := hstep1
        _ ≤ x ^ ((3 / 4 : ℝ)) := hkey
        _ ≤ x ^ α := Real.rpow_le_rpow_of_exponent_le hx1 hα34
        _ ≤ h := hxα
    have hb := hT (x + h) (by linarith) h hthr (by linarith)
    rw [show (x + h) - h = x from by ring] at hb
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith : (1 : ℝ) < x)
    have hlogle : Real.log x ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
    have hpow : Real.log (x + h) ^ (-A) ≤ Real.log x ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hlogpos hlogle (by linarith : -A ≤ 0)
    calc |Chebyshev.psi (x + h) - Chebyshev.psi x - h|
        ≤ K * h * Real.log (x + h) ^ (-A) := hb
      _ ≤ K * h * Real.log x ^ (-A) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hK.le hh0)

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
  -- The proof is complete once HuxleyPsiInterval is formalized; see the
  -- BLOCKED line in PROGRESS.md.  The reduction helper is fully proved.
  obtain ⟨C, X, hC, hX, hbound⟩ :=
    medium_subrange_of_huxley_t12960 A (3 / 4 : ℝ) hA (le_refl _) sorry
  exact ⟨C, X, hC, hX, fun x h hx1 hx2 _ _ hx5 => hbound x h hx1 hx2 hx5⟩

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
  -- Same single open input HuxleyPsiInterval; see PROGRESS.md.
  obtain ⟨C, X, hC, hX, hbound⟩ :=
    medium_subrange_of_huxley_t12960 A (4 / 5 : ℝ) hA (by norm_num) sorry
  exact ⟨C, X, hC, hX, fun x h hx1 hx2 _ _ hx5 => hbound x h hx1 hx2 hx5⟩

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
  -- Same single open input HuxleyPsiInterval; see PROGRESS.md.
  obtain ⟨C, X, hC, hX, hbound⟩ :=
    medium_subrange_of_huxley_t12960 A (9 / 10 : ℝ) hA (by norm_num) sorry
  exact ⟨C, X, hC, hX, fun x h hx1 hx2 _ hx4 => hbound x h hx1 hx2 hx4⟩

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
