/-
Split of HelfgottArcs.major_1_3.
The target major arc bound for the convolution weight obtained from etaT2 and two
copies of eta1 is proved from five leaves: the finite-height zero input, the
analytic major arc estimate, the exponential tail bound at height 10^8 / q, the
threshold comparison and the final numerical error budget. No new definitions
are introduced.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.Statements

namespace LeanLab.HelfgottArcs
open LeanLab.GRHComputations
open scoped ArithmeticFunction

/-- LEAF: the GRH input supplies the zero-location hypothesis up to height
10^8 / q for every primitive character of modulus q <= 300000. -/
theorem leaf_zeros_of_input (hG : HelfgottInput) (q : ℕ) [NeZero q] (hq : q ≤ 300000)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 10 ^ 8 / (q : ℝ) → s.re = 1 / 2 := by
  sorry

/-- LEAF: the analytic major arc estimate for the convolution weight
mconv etaT2 (mconv eta1 eta1) with an explicit smooth-error bound at a height
T0 above max(4 pi^2 |delta|) 100, assuming no zeros of the character
L-function off the critical line up to T0. -/
theorem leaf_analytic_major_bound (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T0 : ℝ)
    (hT0 : max (4 * Real.pi ^ 2 * |δ|) 100 ≤ T0)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T0 → s.re = 1 / 2) :
    MajorShape (mconv etaT2 (mconv eta1 eta1)) χ δ x
      (T0 * Real.log ((q : ℝ) * T0 / (2 * Real.pi)) *
          (3.5 * Real.exp (-0.1598 * T0) +
            0.64 * (if δ = 0 then (0 : ℝ) else
              Real.exp (-0.1065 * (T0 / (Real.pi * |δ|)) ^ 2))) +
        (1.675 * Real.sqrt T0 * Real.log ((q : ℝ) * T0) + 5.056 * 1.37259 * Real.sqrt T0 +
          1.954 * Real.log (q : ℝ) + 51.047) / Real.sqrt x +
        (6 + 22 * |δ|) / x + (Real.log (q : ℝ) + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x)) := by
  sorry

/-- LEAF: the exponential tail in the analytic error bound at T0 = 10^8 / q
is at most 4.269e-14 / q for 1 <= q <= 300000 and |delta| <= 1.2e6 / q. -/
theorem leaf_tail_le {q δ : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    1e8 / q * Real.log (q * (1e8 / q) / (2 * Real.pi)) *
        (3.5 * Real.exp (-0.1598 * (1e8 / q)) +
          0.64 * (if δ = 0 then (0 : ℝ) else
            Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2))) ≤
      4.269e-14 / q := by
  sorry

/-- LEAF: the height T0 = 10^8 / q satisfies the lower threshold
max(4 pi^2 |delta|) 100 <= T0 for 1 <= q <= 300000 and |delta| <= 1.2e6 / q. -/
theorem leaf_threshold_le {q δ : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    max (4 * Real.pi ^ 2 * |δ|) 100 ≤ 1e8 / q := by
  sorry

/-- LEAF: the final numerical comparison showing the explicit intermediate
error bound is at most 4.269e-14 / q + (380600 / sqrt q + 76) / sqrt x. -/
theorem leaf_error_budget_le {q x δ : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    (hx : 10 ^ 8 ≤ x) (hδ : |δ| ≤ 4 * 300000 / q) :
    4.269e-14 / q +
      (1.675 * Real.sqrt (1e8 / q) * Real.log (q * (1e8 / q)) +
          (5.056 * 1.37259) * Real.sqrt (1e8 / q) + 1.954 * Real.log q + 51.047) / Real.sqrt x +
      (6 + 22 * |δ|) / x + (Real.log q + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x) ≤
      4.269e-14 / q + 1 / Real.sqrt x * (380600 / Real.sqrt q + 76) := by
  sorry

/-- The split theorem: the exact target statement assembled from the five
leaves with no remaining sorry. -/
theorem major_1_3_split (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q] (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ) (hδ : |δ| ≤ 4 * 300000 / q) : MajorShape (mconv etaT2 (mconv eta1 eta1)) χ δ x (4.269e-14 / q + 1 / Real.sqrt x * (380600 / Real.sqrt q + 76)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqr : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hx0 : (0 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hx1 : (1 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hT0 : max (4 * Real.pi ^ 2 * |δ|) 100 ≤ 1e8 / (q : ℝ) :=
    leaf_threshold_le hq1 hqr hδ
  have hzeros := leaf_zeros_of_input hG q hq χ hχ
  have hana := leaf_analytic_major_bound x hx1 q χ hχ δ (1e8 / (q : ℝ)) hT0
    (fun s hs h0 h1 him => hzeros s hs h0 h1 (by norm_num at him ⊢; exact him))
  have htail := leaf_tail_le hq1 hqr hδ
  have hA : MajorShape (mconv etaT2 (mconv eta1 eta1)) χ δ x
      (4.269e-14 / (q : ℝ) +
        (1.675 * Real.sqrt (1e8 / (q : ℝ)) * Real.log ((q : ℝ) * (1e8 / (q : ℝ))) +
          (5.056 * 1.37259) * Real.sqrt (1e8 / (q : ℝ)) +
          1.954 * Real.log (q : ℝ) + 51.047) / Real.sqrt x +
        (6 + 22 * |δ|) / x + (Real.log (q : ℝ) + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x)) := by
    unfold MajorShape at hana ⊢
    refine hana.trans ?_
    apply mul_le_mul_of_nonneg_right ?_ hx0
    linarith [htail]
  have hbudget := leaf_error_budget_le hq1 hqr hx hδ
  exact hA.trans (mul_le_mul_of_nonneg_right hbudget hx0)

end LeanLab.HelfgottArcs
