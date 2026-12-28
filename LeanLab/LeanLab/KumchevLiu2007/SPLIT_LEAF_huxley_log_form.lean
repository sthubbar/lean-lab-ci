/-
Split of the sealed short interval logarithm-saving statement in
`LeanLab.KumchevLiu2007.DecompF11632` into three smaller estimates for the
Chebyshev psi difference, with the sealed statement assembled from those
estimates without a hole of its own.  The statements cover the lower part of
the interval range, the middle part, and the global logarithm-saving bound
used to absorb the very long intervals.  No existing declaration is changed
and no new definition is added.
-/
import LeanLab.KumchevLiu2007.DecompF11632
import LeanLab.PNTPort.StrongPNT.StrongPNT
import LeanLab.Halupczok2012.ShortSWHuxley

namespace LeanLab.KumchevLiu2007.F11632

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

open LeanLab.KumchevLiu2007.Task556a

/-- CONDITIONAL on HuxleyPsiInterval: the short subrange x^(7/12+δ) ≤ h ≤ x^(3/4)
follows from psi_interval_of_huxley at ε = δ/2 with N = x + h and Y = h. -/
private lemma short_subrange_of_huxley_t13032 (δ A : ℝ) (hδ : 0 < δ) (hδ6 : δ < 1 / 6)
    (hA : 0 < A)
    (huxley : LeanLab.Halupczok2012.ShortSiegelWalfisz.HuxleyPsiInterval) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x ^ (3 / 4 : ℝ) →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
          C_H * h * Real.log x ^ (-A) := by
  have hε : 0 < δ / 2 := half_pos hδ
  obtain ⟨K, hK, hEv⟩ :=
    LeanLab.Halupczok2012.ShortSiegelWalfisz.psi_interval_of_huxley huxley
      (ε := δ / 2) (P := A) hε hA
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hEv
  let xthresh : ℝ := (2 : ℝ) ^ ((7 / 12 + δ / 2) / (δ / 2))
  refine ⟨K, max (max T xthresh) 2, hK, ?_, ?_⟩
  · norm_num
  · intro x h hx hxδ hh34
    rcases max_le_iff.mp hx with ⟨hxmax, hx2⟩
    rcases max_le_iff.mp hxmax with ⟨hxT, hxbig⟩
    have hx2' : (2 : ℝ) ≤ x := by linarith [hx2]
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hh0 : 0 ≤ h := le_trans (Real.rpow_nonneg hx0.le _) hxδ
    have hxpow : (2 : ℝ) ^ ((7 / 12 : ℝ) + δ / 2) ≤ x ^ (δ / 2) := by
      have hxt0 : 0 ≤ xthresh := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
      have heq : xthresh ^ (δ / 2) = (2 : ℝ) ^ ((7 / 12 : ℝ) + δ / 2) := by
        dsimp [xthresh]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [ne_of_gt hε]
      have hxr := Real.rpow_le_rpow hxt0 hxbig (le_of_lt hε)
      rwa [heq] at hxr
    have hkey : (2 * x) ^ ((7 / 12 : ℝ) + δ / 2) ≤ x ^ (7 / 12 + δ) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      have hstep : x ^ (δ / 2) * x ^ ((7 / 12 : ℝ) + δ / 2) = x ^ (7 / 12 + δ) := by
        rw [← Real.rpow_add hx0]
        ring_nf
      calc (2 : ℝ) ^ ((7 / 12 : ℝ) + δ / 2) * x ^ ((7 / 12 : ℝ) + δ / 2)
          ≤ x ^ (δ / 2) * x ^ ((7 / 12 : ℝ) + δ / 2) :=
            mul_le_mul_of_nonneg_right hxpow (Real.rpow_nonneg hx0.le _)
        _ = x ^ (7 / 12 + δ) := hstep
    have hxle2x : x + h ≤ 2 * x := by
      have hh34x : h ≤ x := by
        calc h ≤ x ^ (3 / 4 : ℝ) := hh34
          _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
          _ = x := Real.rpow_one x
      linarith
    have hthr : (x + h) ^ ((7 / 12 : ℝ) + δ / 2) ≤ h := by
      calc (x + h) ^ ((7 / 12 : ℝ) + δ / 2)
          ≤ (2 * x) ^ ((7 / 12 : ℝ) + δ / 2) :=
            Real.rpow_le_rpow (by linarith : 0 ≤ x + h) hxle2x (by linarith [hδ] : 0 ≤ (7 / 12 : ℝ) + δ / 2)
        _ ≤ x ^ (7 / 12 + δ) := hkey
        _ ≤ h := hxδ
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

/-- CONDITIONAL on HuxleyPsiInterval: the medium range x^(3/4) ≤ h ≤ x follows
from psi_interval_of_huxley at ε = 1/13 with N = x + h and Y = h. -/
private lemma medium_subrange_of_huxley_t13032 (A : ℝ) (hA : 0 < A)
    (huxley : LeanLab.Halupczok2012.ShortSiegelWalfisz.HuxleyPsiInterval) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (3 / 4 : ℝ) ≤ h → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
          C_H * h * Real.log x ^ (-A) := by
  obtain ⟨K, hK, hEv⟩ :=
    LeanLab.Halupczok2012.ShortSiegelWalfisz.psi_interval_of_huxley huxley
      (ε := 1 / 13) (P := A) (by norm_num : (0 : ℝ) < 1 / 13) hA
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨K, max (max T (2 ^ 100)) 2, hK, ?_, ?_⟩
  · norm_num
  · intro x h hx hx34 hhx
    rcases max_le_iff.mp hx with ⟨hxmax, hx2⟩
    rcases max_le_iff.mp hxmax with ⟨hxT, hx100⟩
    have hx2' : (2 : ℝ) ≤ x := by
      have h2 : (2 : ℝ) ≤ 2 ^ (100 : ℕ) := by norm_num
      exact h2.trans hx100
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hα0 : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx0.le (3 / 4 : ℝ)
    have hh0 : 0 ≤ h := hα0.trans hx34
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
        _ ≤ h := hx34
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

/-- LEAF: Step 1, the short interval estimate restricted to the lower part of
the length range.  For every 0 < δ < 1/6 and A > 0 there are C_H > 0 and
x_H ≥ 2 such that whenever x ≥ x_H and x^(7/12+δ) ≤ h ≤ x^(3/4), the
centered Chebyshev psi difference over [x, x+h] is at most
C_H * h * (log x)^(-A). -/
theorem LEAF_huxley_short_low_h (δ A : ℝ) (hδ : 0 < δ) (hδ6 : δ < 1 / 6)
    (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x ^ (3 / 4 : ℝ) →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  obtain ⟨C, X, hC, hX, hbound⟩ :=
    short_subrange_of_huxley_t13032 δ A hδ hδ6 hA sorry
  exact ⟨C, X, hC, hX, hbound⟩

private lemma two_le_exp_two_k7q2 : (2 : ℝ) ≤ Real.exp 2 := by
  have h := Real.add_one_le_exp 1
  have h2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  linarith

private lemma exp_neg_sqrt_mul_le_log_rpow_neg_k7q2
    (B c M : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop,
      M * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) ≤
        max M 1 * Real.log x ^ (-B) := by
  have htend : Filter.Tendsto (fun x : ℝ => Real.log x ^ ((1 : ℝ) / 2))
      Filter.atTop Filter.atTop := by
    simpa [Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  have hzero : Filter.Tendsto (fun t : ℝ => t ^ (2 * B) * Real.exp (-c * t))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * B) c hc
  have hcomp : Filter.Tendsto
      (fun x : ℝ => M * (Real.log x ^ ((1 : ℝ) / 2)) ^ (2 * B) *
        Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun t : ℝ => M * (t ^ (2 * B) * Real.exp (-c * t)))
        Filter.atTop (nhds (M * 0)) :=
      hzero.const_mul M
    have h2 := h1.comp htend
    simpa [Function.comp_def, mul_assoc] using h2
  have hmaxpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop,
      M * (Real.log x ^ ((1 : ℝ) / 2)) ^ (2 * B) *
        Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) < max M 1 :=
    hcomp.eventually (eventually_lt_nhds hmaxpos)
  have hlogev : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlogev, hsmall] with x hx1 hxlt
  have hu0 : 0 ≤ Real.log x := by linarith
  have hupos : 0 < Real.log x := by linarith
  have hpoweq : (Real.log x ^ ((1 : ℝ) / 2)) ^ (2 * B) = Real.log x ^ B := by
    rw [← Real.rpow_mul hu0, show ((1 : ℝ) / 2) * (2 * B) = B by ring]
  have hdiv := div_le_div_of_nonneg_right hxlt.le (Real.rpow_nonneg hu0 B)
  have hleft : M * (Real.log x ^ ((1 : ℝ) / 2)) ^ (2 * B) *
        Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) / Real.log x ^ B =
      M * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) := by
    rw [hpoweq]
    have hBpos : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hupos B
    field_simp [hBpos.ne']
  have hright : max M 1 / Real.log x ^ B =
      max M 1 * Real.log x ^ (-B) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hu0 B]
  rw [hleft, hright] at hdiv
  exact hdiv

/-- LEAF: Step 2, the global logarithm-saving bound for Chebyshev psi.  For
every B > 0 there are C_H > 0 and x_H ≥ 2 such that for all x ≥ x_H,
|ψ(x) - x| ≤ C_H * x * (log x)^(-B), which is the elementary long interval
input used to absorb the very long subintervals. -/
theorem LEAF_huxley_global_psi_log_saving (B : ℝ) (hB : 0 < B) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x : ℝ), x_H ≤ x →
        |Chebyshev.psi x - x| ≤ C_H * x * Real.log x ^ (-B) := by
  obtain ⟨c, hc, hO⟩ := StrongPNT
  obtain ⟨C0, hbound⟩ := hO.bound
  obtain ⟨Xb, hXb⟩ := Filter.eventually_atTop.1 hbound
  have hscalar := exp_neg_sqrt_mul_le_log_rpow_neg_k7q2 B c (max C0 0) hB hc
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.1 hscalar
  refine ⟨max (max C0 0) 1, max (max Xb Xs) (Real.exp 2), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  · exact two_le_exp_two_k7q2.trans (le_max_right _ _)
  intro x hx
  rcases max_le_iff.mp hx with ⟨hxBS, hxe⟩
  rcases max_le_iff.mp hxBS with ⟨hxXb, hxXs⟩
  have hx0 : 0 < x := (Real.exp_pos 2).trans_le hxe
  have hlog2 : 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hxe
    simpa using h
  have hlogpos : 0 < Real.log x := by linarith
  have hb := hXb x hxXb
  have hb' : |Chebyshev.psi x - x| ≤
      C0 * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2))) := by
    have hb2 := hb
    simp only [Real.norm_eq_abs] at hb2
    rw [abs_of_pos (mul_pos hx0 (Real.exp_pos _))] at hb2
    simpa [ChebyshevPsi, Pi.sub_apply] using hb2
  have hC0le : C0 ≤ max C0 0 := le_max_left C0 0
  have hbM : |Chebyshev.psi x - x| ≤
      (max C0 0) * x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) := by
    calc |Chebyshev.psi x - x|
        ≤ C0 * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2))) := hb'
      _ ≤ (max C0 0) * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_right hC0le
            (mul_pos hx0 (Real.exp_pos _)).le
      _ = (max C0 0) * x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) := by ring
  have hs := hXs x hxXs
  calc |Chebyshev.psi x - x|
      ≤ (max C0 0) * x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) := hbM
    _ = x * ((max C0 0) * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2))) := by ring
    _ ≤ x * (max (max C0 0) 1 * Real.log x ^ (-B)) :=
        mul_le_mul_of_nonneg_left hs hx0.le
    _ = max (max C0 0) 1 * x * Real.log x ^ (-B) := by ring

/-- LEAF: Step 3, the middle part of the length range.  For every A > 0 there
are C_H > 0 and x_H ≥ 2 such that whenever x ≥ x_H, x^(3/4) ≤ h ≤ x and
h * (log x)^(2 : ℝ) ≤ x, the centered Chebyshev psi difference over [x, x+h]
is at most C_H * h * (log x)^(-A). -/
theorem LEAF_huxley_medium_h (A : ℝ) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧
      ∀ (x h : ℝ), x_H ≤ x → x ^ (3 / 4 : ℝ) ≤ h →
        h * Real.log x ^ (2 : ℝ) ≤ x → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  obtain ⟨C, X, hC, hX, hbound⟩ :=
    medium_subrange_of_huxley_t13032 A hA sorry
  exact ⟨C, X, hC, hX, fun x h hx hx34 _ hhx => hbound x h hx hx34 hhx⟩

private lemma psi_error_abs_split (x h : ℝ) :
    |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
      |Chebyshev.psi (x + h) - (x + h)| + |Chebyshev.psi x - x| := by
  have h_eq : Chebyshev.psi (x + h) - Chebyshev.psi x - h =
      (Chebyshev.psi (x + h) - (x + h)) - (Chebyshev.psi x - x) := by ring
  rw [h_eq]
  have h1 := abs_add_le (Chebyshev.psi (x + h) - (x + h)) (-(Chebyshev.psi x - x))
  have h2 : |-(Chebyshev.psi x - x)| = |Chebyshev.psi x - x| := abs_neg _
  have h3 : (Chebyshev.psi (x + h) - (x + h)) + -(Chebyshev.psi x - x) =
      (Chebyshev.psi (x + h) - (x + h)) - (Chebyshev.psi x - x) := by ring
  rw [h3, h2] at h1
  exact h1

private lemma log_ge_two_of_exp_two_le {x : ℝ} (hx : Real.exp 2 ≤ x) :
    2 ≤ Real.log x := by
  have h := Real.log_le_log (Real.exp_pos 2) hx
  rwa [Real.log_exp] at h

private lemma long_interval_glue (A C x h : ℝ) (hA : 0 < A)
    (hx : Real.exp 2 ≤ x)
    (hh0 : 0 < h) (hhx : h ≤ x)
    (hxlong : x ≤ h * Real.log x ^ (2 : ℝ)) (hC : 0 < C) :
    C * (x + h) * Real.log (x + h) ^ (-(A + 2)) +
        C * x * Real.log x ^ (-(A + 2)) ≤
      (3 * C) * h * Real.log x ^ (-A) := by
  have hx0 : 0 < x := (Real.exp_pos 2).trans_le hx
  have hLx2 : 2 ≤ Real.log x := log_ge_two_of_exp_two_le hx
  have hLx0 : 0 < Real.log x := by linarith
  have hxle : x ≤ x + h := by linarith
  have hLx_le : Real.log x ≤ Real.log (x + h) := Real.log_le_log hx0 hxle
  have hLxh0 : 0 < Real.log (x + h) := hLx0.trans_le hLx_le
  have hpow_le : Real.log (x + h) ^ (-(A + 2)) ≤ Real.log x ^ (-(A + 2)) := by
    apply Real.rpow_le_rpow_of_nonpos hLx0 hLx_le
    linarith
  have hPx_nonneg : 0 ≤ Real.log x ^ (-(A + 2)) := Real.rpow_nonneg hLx0.le _
  have hPxh_nonneg : 0 ≤ Real.log (x + h) ^ (-(A + 2)) :=
    Real.rpow_nonneg hLxh0.le _
  have hterm1 : (x + h) * Real.log (x + h) ^ (-(A + 2)) ≤
      (2 * x) * Real.log x ^ (-(A + 2)) := by
    calc (x + h) * Real.log (x + h) ^ (-(A + 2))
        ≤ (2 * x) * Real.log (x + h) ^ (-(A + 2)) := by
          apply mul_le_mul_of_nonneg_right _ hPxh_nonneg
          linarith
      _ ≤ (2 * x) * Real.log x ^ (-(A + 2)) := by
          apply mul_le_mul_of_nonneg_left hpow_le
          exact mul_nonneg (by norm_num) hx0.le
  have hsum : C * (x + h) * Real.log (x + h) ^ (-(A + 2)) +
        C * x * Real.log x ^ (-(A + 2)) ≤
      C * ((2 * x) * Real.log x ^ (-(A + 2)) +
        x * Real.log x ^ (-(A + 2))) := by
    have hcomb : C * (x + h) * Real.log (x + h) ^ (-(A + 2)) +
        C * x * Real.log x ^ (-(A + 2)) =
        C * ((x + h) * Real.log (x + h) ^ (-(A + 2)) +
          x * Real.log x ^ (-(A + 2))) := by ring
    rw [hcomb]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact add_le_add hterm1 le_rfl
  have hPident : Real.log x ^ (2 : ℝ) * Real.log x ^ (-(A + 2)) =
      Real.log x ^ (-A) := by
    rw [← Real.rpow_add hLx0]
    congr 1
    ring
  have hxP : x * Real.log x ^ (-(A + 2)) ≤ h * Real.log x ^ (-A) := by
    calc x * Real.log x ^ (-(A + 2))
        ≤ (h * Real.log x ^ (2 : ℝ)) * Real.log x ^ (-(A + 2)) :=
          mul_le_mul_of_nonneg_right hxlong hPx_nonneg
      _ = h * (Real.log x ^ (2 : ℝ) * Real.log x ^ (-(A + 2))) := by ring
      _ = h * Real.log x ^ (-A) := by rw [hPident]
  have hsum2 : (2 * x) * Real.log x ^ (-(A + 2)) +
        x * Real.log x ^ (-(A + 2)) ≤ 3 * (h * Real.log x ^ (-A)) := by
    have h3 := mul_le_mul_of_nonneg_left hxP (show (0 : ℝ) ≤ 3 by norm_num)
    have heq : (2 * x) * Real.log x ^ (-(A + 2)) +
        x * Real.log x ^ (-(A + 2)) =
        3 * (x * Real.log x ^ (-(A + 2))) := by ring
    rw [heq]
    exact h3
  calc
    C * (x + h) * Real.log (x + h) ^ (-(A + 2)) +
        C * x * Real.log x ^ (-(A + 2))
      ≤ C * ((2 * x) * Real.log x ^ (-(A + 2)) +
          x * Real.log x ^ (-(A + 2))) := hsum
    _ ≤ C * (3 * (h * Real.log x ^ (-A))) :=
        mul_le_mul_of_nonneg_left hsum2 hC.le
    _ = (3 * C) * h * Real.log x ^ (-A) := by ring

private lemma bound_above_34 (A C_P C_M x_P x_M : ℝ)
    (hA : 0 < A) (hCP : 0 < C_P)
    (hP : ∀ x : ℝ, x_P ≤ x →
      |Chebyshev.psi x - x| ≤ C_P * x * Real.log x ^ (-(A + 2)))
    (hM : ∀ x h : ℝ, x_M ≤ x → x ^ (3 / 4 : ℝ) ≤ h →
      h * Real.log x ^ (2 : ℝ) ≤ x → h ≤ x →
        |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
          C_M * h * Real.log x ^ (-A))
    (x h : ℝ) (hxM : x_M ≤ x) (hxP : x_P ≤ x) (hxe : Real.exp 2 ≤ x)
    (hx34 : x ^ (3 / 4 : ℝ) ≤ h) (hhx : h ≤ x) :
    |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
      max C_M (3 * C_P) * h * Real.log x ^ (-A) := by
  have hx0 : 0 < x := (Real.exp_pos 2).trans_le hxe
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hx34
  have hLx0 : 0 < Real.log x := by
    have hLx2 := log_ge_two_of_exp_two_le hxe
    linarith
  by_cases hmed : h * Real.log x ^ (2 : ℝ) ≤ x
  · have hb := hM x h hxM hx34 hmed hhx
    have hCmax : C_M ≤ max C_M (3 * C_P) := le_max_left _ _
    calc |Chebyshev.psi (x + h) - Chebyshev.psi x - h|
        ≤ C_M * h * Real.log x ^ (-A) := hb
      _ ≤ max C_M (3 * C_P) * h * Real.log x ^ (-A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCmax hh0.le)
            (Real.rpow_nonneg hLx0.le _)
  · have hxlong : x ≤ h * Real.log x ^ (2 : ℝ) := le_of_lt (not_le.mp hmed)
    have hP1 := hP (x + h) (by linarith)
    have hP2 := hP x hxP
    have htri := psi_error_abs_split x h
    have hglue := long_interval_glue A C_P x h hA hxe hh0 hhx hxlong hCP
    have hCmax : 3 * C_P ≤ max C_M (3 * C_P) := le_max_right _ _
    calc |Chebyshev.psi (x + h) - Chebyshev.psi x - h|
        ≤ |Chebyshev.psi (x + h) - (x + h)| + |Chebyshev.psi x - x| := htri
      _ ≤ C_P * (x + h) * Real.log (x + h) ^ (-(A + 2)) +
            C_P * x * Real.log x ^ (-(A + 2)) := add_le_add hP1 hP2
      _ ≤ (3 * C_P) * h * Real.log x ^ (-A) := hglue
      _ ≤ max C_M (3 * C_P) * h * Real.log x ^ (-A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCmax hh0.le)
            (Real.rpow_nonneg hLx0.le _)

/-- Exact statement of the sealed leaf, assembled from the three estimates
above with no hole of its own and without using the original declaration. -/
theorem LEAF_huxley_log_form_split (δ A : ℝ) (hδ : 0 < δ) (hδ5 : δ < 5 / 12) (hA : 0 < A) :
    ∃ (C_H x_H : ℝ), 0 < C_H ∧ 2 ≤ x_H ∧ ∀ (x h : ℝ), x_H ≤ x → x ^ (7 / 12 + δ) ≤ h → h ≤ x → |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ C_H * h * Real.log x ^ (-A) := by
  obtain ⟨C_P, x_P, hCP, hxP, hP⟩ :=
    LEAF_huxley_global_psi_log_saving (A + 2) (by linarith)
  obtain ⟨C_M, x_M, hCM, hxM, hM⟩ := LEAF_huxley_medium_h A hA
  by_cases hδ6 : δ < 1 / 6
  · obtain ⟨C_S, x_S, hCS, hxS, hS⟩ :=
      LEAF_huxley_short_low_h δ A hδ hδ6 hA
    refine ⟨max (max C_S C_M) (3 * C_P),
      max (max x_S x_M) (max x_P (Real.exp 2)), ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hCS
        ((le_max_left C_S C_M).trans (le_max_left _ _))
    · exact hxS.trans ((le_max_left x_S x_M).trans (le_max_left _ _))
    intro x h hx hl hhx
    rcases max_le_iff.mp hx with ⟨hxSM, hxPexp⟩
    rcases max_le_iff.mp hxSM with ⟨hxS', hxM'⟩
    rcases max_le_iff.mp hxPexp with ⟨hxP', hxe⟩
    by_cases hcut : h ≤ x ^ (3 / 4 : ℝ)
    · have hx0 : 0 < x := (Real.exp_pos 2).trans_le hxe
      have hLx0 : 0 < Real.log x := by
        have hLx2 := log_ge_two_of_exp_two_le hxe
        linarith
      have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hl
      have hb := hS x h hxS' hl hcut
      have hCmax : C_S ≤ max (max C_S C_M) (3 * C_P) :=
        (le_max_left C_S C_M).trans (le_max_left _ _)
      calc |Chebyshev.psi (x + h) - Chebyshev.psi x - h|
          ≤ C_S * h * Real.log x ^ (-A) := hb
        _ ≤ max (max C_S C_M) (3 * C_P) * h * Real.log x ^ (-A) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCmax hh0.le)
              (Real.rpow_nonneg hLx0.le _)
    · have hx34 : x ^ (3 / 4 : ℝ) ≤ h := le_of_lt (lt_of_not_ge hcut)
      have hb := bound_above_34 A C_P C_M x_P x_M hA hCP hP hM x h
        hxM' hxP' hxe hx34 hhx
      have hx0 : 0 < x := (Real.exp_pos 2).trans_le hxe
      have hLx0 : 0 < Real.log x := by
        have hLx2 := log_ge_two_of_exp_two_le hxe
        linarith
      have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hx34
      have hCmax : max C_M (3 * C_P) ≤ max (max C_S C_M) (3 * C_P) :=
        max_le ((le_max_right C_S C_M).trans (le_max_left _ _)) (le_max_right _ _)
      calc |Chebyshev.psi (x + h) - Chebyshev.psi x - h|
          ≤ max C_M (3 * C_P) * h * Real.log x ^ (-A) := hb
        _ ≤ max (max C_S C_M) (3 * C_P) * h * Real.log x ^ (-A) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCmax hh0.le)
              (Real.rpow_nonneg hLx0.le _)
  · have hδ6' : 1 / 6 ≤ δ := le_of_not_gt hδ6
    refine ⟨max C_M (3 * C_P), max x_M (max x_P (Real.exp 2)), ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hCM (le_max_left _ _)
    · exact hxM.trans (le_max_left _ _)
    intro x h hx hl hhx
    rcases max_le_iff.mp hx with ⟨hxM', hxPexp⟩
    rcases max_le_iff.mp hxPexp with ⟨hxP', hxe⟩
    have hx1 : (1 : ℝ) ≤ x := by
      have h := (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 2 by norm_num)).trans hxe
      simpa using h
    have hpow : x ^ (3 / 4 : ℝ) ≤ x ^ (7 / 12 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hx34 : x ^ (3 / 4 : ℝ) ≤ h := hpow.trans hl
    exact bound_above_34 A C_P C_M x_P x_M hA hCP hP hM x h
      hxM' hxP' hxe hx34 hhx

end LeanLab.KumchevLiu2007.F11632
