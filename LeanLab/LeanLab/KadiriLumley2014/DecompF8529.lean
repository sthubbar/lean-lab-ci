/-
FREE-nv-5 task8529 split for the low-height zero sum on the four high rows.

The assembly is proved from four leaves. The leaves isolate the finite critical-line
information, the endpoint power, the rowwise smoothing mass, and the final numeric
multiplication. AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_high

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open Task64
open scoped ComplexConjugate

/-- The unweighted smoothing mass allowed on each of the four high rows after the
endpoint factor has been separated. -/
def lowHeightMassBudgetF8529 : ℕ → ℝ
  | 58 => 38000000000
  | 59 => 23100000000
  | 60 => 14040000000
  | 150 => 40000000000
  | _ => 0

/-- LEAF: The finite critical-line verification at ordinate cutoff 30610000000 gives
real part one half for every zero in the open critical strip below that cutoff. -/
theorem finite_critical_line_low_F8529 (z : ℂ) (hz : riemannZeta z = 0)
    (hz0 : 0 < z.re) (hz1 : z.re < 1) (hγ : |z.im| ≤ 30610000000) :
    z.re = 1 / 2 := by
  sorry

/-- LEAF: On the critical line, the endpoint power is minus one half, so each absolute
zero summand is the endpoint factor times the smoothing weight. -/
theorem low_height_pointwise_F8529 {r : PrintedRow} {X : ℝ} (hX : 0 < X)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) (hρ : ρ.1.re = 1 / 2) :
    zeroSummand r.m r.deltaQ r.uQ X ρ =
      X ^ (-(1 / 2) : ℝ) *
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG r.m r.deltaQ r.uQ ρ‖) := by
  unfold zeroSummand
  rw [hρ]
  norm_num
  simp [Real.rpow_neg hX.ne']

/-- LEAF: Partial summation of the smoothing weights for zeros with ordinate at most
30610000000 bounds their total by the row mass below. -/
theorem low_height_mass_F8529 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hcrit : ∀ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000), (ρ : ℂ).re = 1 / 2) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          ‖smoothingG r.m r.deltaQ r.uQ ρ‖) ≤ lowHeightMassBudgetF8529 r.logIndex := by
  sorry

/-- LEAF: The endpoint factor for each high row multiplies its row mass to at most the
printed zero budget. -/
theorem low_height_factor_numeric_F8529 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    rowEndpointX r ^ (-(1 / 2) : ℝ) * lowHeightMassBudgetF8529 r.logIndex ≤
      highRowLowZeroBudgetS10 r.logIndex := by
  sorry

/-- The exact low-height zero-sum statement, assembled from the four preceding steps. -/
theorem endpoint_low_height_zero_sum_high_S10_F8529 {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex) (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highRowLowZeroBudgetS10 r.logIndex := by
  have hX : 0 < rowEndpointX r := by
    have hs := table_small_steps r hr
    have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
    have hL : r.logIndex ≠ 0 := by
      simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    unfold rowEndpointX PrintedRow.threshold
    rw [if_neg hL]
    positivity
  have hcrit : ∀ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
      (ρ : ℂ).re = 1 / 2 := by
    intro ρ hρ
    exact finite_critical_line_low_F8529 (ρ : ℂ) ρ.property.1 ρ.property.2.1 ρ.property.2.2
      (Finset.mem_filter.mp hρ).2
  have hpt : ∀ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
        rowEndpointX r ^ (-(1 / 2) : ℝ) *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            ‖smoothingG r.m r.deltaQ r.uQ ρ‖) := by
    intro ρ hρ
    rw [low_height_pointwise_F8529 r hX ρ (hcrit ρ hρ)]
  have hmass := low_height_mass_F8529 r hr hhigh s hcrit
  calc
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
        ≤ ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
          rowEndpointX r ^ (-(1 / 2) : ℝ) *
            ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              ‖smoothingG r.m r.deltaQ r.uQ ρ‖) := Finset.sum_le_sum hpt
    _ = rowEndpointX r ^ (-(1 / 2) : ℝ) *
        ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            ‖smoothingG r.m r.deltaQ r.uQ ρ‖) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ρ hρ
          ring
    _ ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) * lowHeightMassBudgetF8529 r.logIndex := by
          exact mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ highRowLowZeroBudgetS10 r.logIndex :=
          low_height_factor_numeric_F8529 r hr hhigh

end LeanLab.KadiriLumley2014.Task92
