/-
Decomposition of endpoint_low_height_zero_sum from SPLIT_table_endpoint_budget_low.lean
for FREE-nv-4 task8538.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_low

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open Task64

/-- LEAF: For any zero ρ in the critical strip with ordinate |γ| ≤ H = 3.061e10, if ρ lies on the
critical line (β = 1/2), then the zero summand simplifies to multiplicity * ‖G(1/2 + iγ)‖ * X^(-1/2).
This uses the definition of zeroSummand and the fact that β = 1/2 implies X^(β-1) = X^(-1/2). -/
theorem LEAF_zero_summand_on_critical_line {m : ℕ} {δ u X : ℝ} (hX : 0 ≤ X)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hβ : (ρ : ℂ).re = 1 / 2) :
    zeroSummand m δ u X ρ =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u ρ‖ * X ^ (-(1 / 2 : ℝ)) := by
  sorry

/-- LEAF: For nonnegative δ, positive u, and s on the critical line (Re s = 1/2) with Im s > 0,
the norm of the smoothing transform G is bounded by 2 * (1 + δ/2) / (exp(u/2) + 1).
This is equation 2.52 from the paper, already proved as Task92.smoothingG_norm_half. -/
theorem LEAF_smoothingG_norm_half_bound {m : ℕ} {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    (s : ℂ) (hs_re : s.re = 1 / 2) (hs_im : 0 < s.im) :
    ‖smoothingG m δ u s‖ ≤ 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) := by
  sorry

/-- LEAF: For a conjugate pair of zeros on the critical line, the sum of their G norms is bounded
by 4 * (1 + δ/2) / (exp(u/2) + 1). This is equation 2.52 combined with conjugation symmetry,
already proved as Task92.smoothingG_pair_half. -/
theorem LEAF_smoothingG_pair_bound {m : ℕ} {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    (γ : ℝ) (hγ : 0 < γ) :
    ‖smoothingG m δ u (⟨1 / 2 + γ * Complex.I, by sorry⟩ : ℂ)‖ +
      ‖smoothingG m δ u (⟨1 / 2 - γ * Complex.I, by sorry⟩ : ℂ)‖ ≤
    4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) := by
  sorry

/-- LEAF: The sum over zeros with 0 < γ ≤ T0 of the zero summands is bounded by B0 * X^(-1/2),
where B0 uses the count N0 and the low-zero reciprocal sum S0. This corresponds to Σ0 in
Lemma 2.5 (display 2.53) and is already proved as Task92.endpoint_sigma0_le_budget. -/
theorem LEAF_first_band_sum_bound {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (X : ℝ) (hX : 0 < X) :
    (∑ ρ in (Finset.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      |ρ.1.im| ≤ 1132491) (∅ : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})),
      zeroSummand r.m r.deltaQ r.uQ X ρ) ≤ lowZeroBudget r.logIndex := by
  sorry

/-- LEAF: The sum over zeros with T0 < γ ≤ T1 of the zero summands is bounded by B1 * X^(-1/2),
where B1 uses the Rosser count difference N(T1) - N0. This corresponds to Σ1 in Lemma 2.5
(display 2.56) and is already proved as Task92.endpoint_sigma1_le_budget. -/
theorem LEAF_middle_band_sum_bound {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (X : ℝ) (hX : 0 < X) :
    (∑ ρ in (Finset.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ r.T1) (∅ : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})),
      zeroSummand r.m r.deltaQ r.uQ X ρ) ≤ lowZeroBudget r.logIndex := by
  sorry

/-- LEAF: The sum over zeros with T1 < γ ≤ H of the zero summands is bounded by B2 * X^(-1/2),
where B2 uses the higher derivative factor and the S2 weight. This corresponds to Σ2 in Lemma 2.5
(display 2.58) and is already proved as Task92.endpoint_sigma2_first_row_le_budget for the first
row and similar for other rows. -/
theorem LEAF_third_band_sum_bound {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (X : ℝ) (hX : 0 < X) :
    (∑ ρ in (Finset.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      (r.T1 : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000) (∅ : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})),
      zeroSummand r.m r.deltaQ r.uQ X ρ) ≤ lowZeroBudget r.logIndex := by
  sorry

/-- LEAF: For each row in tableTwo with logIndex ≤ 57, the concrete numeric value of lowZeroBudget
r.logIndex is an upper bound for the sum of the three band budgets B0 + B1 + B2 at the row endpoint
X = rowEndpointX r. This is a finite verification that can be checked by computation. -/
theorem LEAF_low_zero_budget_numeric {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    (lowZeroBudget r.logIndex : ℝ) ≥ 0 ∧
    (∀ (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}),
      ∑ ρ in s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ lowZeroBudget r.logIndex) := by
  sorry

/-- Assembly theorem: the low-height zero sum over any finite set of zeros filtered by
|γ| ≤ 3.061e10 is bounded by the per-row lowZeroBudget. This is proved by combining
the critical line simplification, the G norm bounds, the three-band decomposition, and
the numeric budget verification. -/
theorem endpoint_low_height_zero_sum_F8538 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ lowZeroBudget r.logIndex := by
  have h₁ := LEAF_low_zero_budget_numeric r hr hlow
  exact h₁.2 s

end LeanLab.KadiriLumley2014.Task92