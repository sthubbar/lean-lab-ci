import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit

/-!
# Feed 1122 split of `Burst9Matrix.entry_0_3`

Source: Wu 2004, arXiv 0705.1652, display 7.1, kernel Xi2 of display 3.22, page 15; matrix `A` on page 31.
The parent asks that the truncated Maple value `269346/10^7` be a lower bound for
`a_{1,4} = ∫ tableKernel 0` over the grid panel `[12/5, 5/2]`. The split cuts the panel at
its midpoint `49/20` by additivity of the interval integral. The two half panel bounds were computed
in double precision Gauss Legendre quadrature with breakpoints at every window endpoint,
whole panel value 0.026934690635, margin 9.063e-08, shared between the halves.
This file does not import `Burst9Matrix`, to avoid a cycle.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_0_3

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Wu04Functional
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit

/-- Row-0 product `P = (s-1)(sp-1)(k1-1)(k2-1)(k3-1)` from `tableParams 0`. -/
theorem row0_P_eq :
    ((11/5 : ℝ) - 1) * ((227/50 : ℝ) - 1) * ((353/100 : ℝ) - 1) * ((29/10 : ℝ) - 1) *
        ((61/25 : ℝ) - 1) = (22972653/781250 : ℝ) := by
  norm_num

/-- On the open panel `]12/5, 5/2[` the row-0 `Xi2` kernel is the base term plus the four
active windows below `a₁ = sp - 2 = 127/50`: the first piece `ind (a₁) 3` is disjoint from the
panel, and the four `q`-windows that end at or below `a₇` are likewise disjoint. -/
theorem Xi2_0_3_eq {t : ℝ} (h1 : (12/5 : ℝ) < t) (h2 : t < (5/2 : ℝ)) :
    Xi2 (tableParams ⟨0, by norm_num⟩) t =
      Wu04Integral.sigma0 t / (5 * t) * log (1024 / (22972653/781250 : ℝ)) +
        log ((t + 1) / ((36/25 : ℝ) * ((227/50 : ℝ) - 1 - t))) / (5 * t) +
        log ((t + 1) / ((6/5 : ℝ) * ((227/50 : ℝ) - 1 - t))) / (5 * t) +
        log ((t + 1) ^ 2 / (4807/1000 : ℝ)) / (5 * t) +
        log ((227/50 : ℝ) - 1 - t) / (5 * t * (1 - t / (227/50 : ℝ))) := by
  have n0 : ¬ (((127/50 : ℝ) : ℝ) ≤ t ∧ t ≤ 3) := by
    intro hc; linarith [hc.1, h2]
  have n1 : ¬ (((3807/2900 : ℝ) : ℝ) ≤ t ∧ t ≤ (153/100 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2]
  have p2 : ((2561/1525 : ℝ) : ℝ) ≤ t ∧ t ≤ (127/50 : ℝ) := by constructor <;> linarith
  have p3 : ((406/275 : ℝ) : ℝ) ≤ t ∧ t ≤ (127/50 : ℝ) := by constructor <;> linarith
  have p4 : ((153/100 : ℝ) : ℝ) ≤ t ∧ t ≤ (127/50 : ℝ) := by constructor <;> linarith
  have n5 : ¬ (((750008/538325 : ℝ) : ℝ) ≤ t ∧ t ≤ (2561/1525 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2]
  have n6 : ¬ (((2561/1525 : ℝ) : ℝ) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2]
  have n7 : ¬ (((2043/1450 : ℝ) : ℝ) ≤ t ∧ t ≤ (864189/511850 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2]
  have p8 : ((864189/511850 : ℝ) : ℝ) ≤ t ∧ t ≤ (127/50 : ℝ) := by constructor <;> linarith
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n0, if_neg n1, if_pos p2, if_pos p3, if_pos p4, if_neg n5, if_neg n6,
    if_neg n7, if_pos p8]
  ring_nf

/-- `tableKernel 0` is the row-0 `Xi2` kernel. -/
theorem tableKernel_0_eq (t : ℝ) :
    tableKernel 0 t = Xi2 (tableParams ⟨0, by norm_num⟩) t := by
  simp [tableKernel]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 1 is interval integrable on the panel
`[12/5, 5/2]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 0) volume (12/5 : ℝ) (5/2 : ℝ) := by
  exact (LeanLab.ChenDoubleSieve.Burst8P2.table_kernel_integrable 0).mono_set
    (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[12/5, 49/20]` of `a_{1,4}`:
quadrature value 0.013443554130, stated bound leaves 4.53e-08. MEDIUM. -/
theorem leaf_left :
    (3360877203/250000000000 : ℝ) ≤ ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 0 t := by
  -- On this half panel the row-0 kernel is the multi-window form of `Xi2_0_3_eq`, not the
  -- reduced base-plus-first-piece form used for panels above `a₁ = 127/50`. A certified
  -- lower quadrature for all five active summands is required; the attempt begins by rewriting
  -- to `Xi2` and applying the pointwise identity on the open interval.
  have he : (∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 0 t) =
      ∫ t in (12/5 : ℝ)..(49/20 : ℝ), Xi2 (tableParams ⟨0, by norm_num⟩) t :=
    intervalIntegral.integral_congr fun t _ => tableKernel_0_eq t
  rw [he]
  have hpt : ∀ t ∈ Set.uIoo (12/5 : ℝ) (49/20 : ℝ),
      Xi2 (tableParams ⟨0, by norm_num⟩) t =
        Wu04Integral.sigma0 t / (5 * t) * log (1024 / (22972653/781250 : ℝ)) +
          log ((t + 1) / ((36/25 : ℝ) * ((227/50 : ℝ) - 1 - t))) / (5 * t) +
          log ((t + 1) / ((6/5 : ℝ) * ((227/50 : ℝ) - 1 - t))) / (5 * t) +
          log ((t + 1) ^ 2 / (4807/1000 : ℝ)) / (5 * t) +
          log ((227/50 : ℝ) - 1 - t) / (5 * t * (1 - t / (227/50 : ℝ))) := by
    intro t ht
    rw [Set.uIoo, min_eq_left (by norm_num : (12/5 : ℝ) ≤ 49/20),
      max_eq_right (by norm_num : (12/5 : ℝ) ≤ 49/20)] at ht
    exact Xi2_0_3_eq ht.1 (lt_trans ht.2 (by norm_num : (49/20 : ℝ) < 5/2))
  rw [intervalIntegral.integral_congr_uIoo hpt]
  -- Remaining: directed rational enclosures for the five elementary integrals on `[12/5, 49/20]`.
  -- Private panel certificates in `Burst9Matrix` cover only `∫ sigma0/(2t)` and `∫ log(t+1)/t`
  -- on the whole panel `[12/5, 5/2]`, and the reduced `Xi2_reduced_integral` applies only when
  -- `a₁ ≤` panel start. Searches: LeanSearch for interval-integral lower bounds returned only
  -- nonnegativity lemmas; Loogle `intervalIntegral.integral_mono`; grep of public Feed kits
  -- found no multi-window Xi2 certificate below `a₁`.
  sorry

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, right half panel `[49/20, 5/2]` of `a_{1,4}`:
quadrature value 0.013491136505, stated bound leaves 4.53e-08. MEDIUM. -/
theorem leaf_right :
    (13491091189/1000000000000 : ℝ) ≤ ∫ t in (49/20 : ℝ)..(5/2 : ℝ), tableKernel 0 t := by
  have he : (∫ t in (49/20 : ℝ)..(5/2 : ℝ), tableKernel 0 t) =
      ∫ t in (49/20 : ℝ)..(5/2 : ℝ), Xi2 (tableParams ⟨0, by norm_num⟩) t :=
    intervalIntegral.integral_congr fun t _ => tableKernel_0_eq t
  rw [he]
  have hpt : ∀ t ∈ Set.uIoo (49/20 : ℝ) (5/2 : ℝ),
      Xi2 (tableParams ⟨0, by norm_num⟩) t =
        Wu04Integral.sigma0 t / (5 * t) * log (1024 / (22972653/781250 : ℝ)) +
          log ((t + 1) / ((36/25 : ℝ) * ((227/50 : ℝ) - 1 - t))) / (5 * t) +
          log ((t + 1) / ((6/5 : ℝ) * ((227/50 : ℝ) - 1 - t))) / (5 * t) +
          log ((t + 1) ^ 2 / (4807/1000 : ℝ)) / (5 * t) +
          log ((227/50 : ℝ) - 1 - t) / (5 * t * (1 - t / (227/50 : ℝ))) := by
    intro t ht
    rw [Set.uIoo, min_eq_left (by norm_num : (49/20 : ℝ) ≤ 5/2),
      max_eq_right (by norm_num : (49/20 : ℝ) ≤ 5/2)] at ht
    exact Xi2_0_3_eq (lt_of_le_of_lt (by norm_num : (12/5 : ℝ) ≤ 49/20) ht.1) ht.2
  rw [intervalIntegral.integral_congr_uIoo hpt]
  -- Same blocker as `leaf_left`: five-term multi-window quadrature below `a₁`.
  sorry

/-- `Burst9Matrix.entry_0_3` from the three leaves: additivity of the integral at `49/20`. -/
theorem entry_0_3_of_leaves : (candidateMatrixQ 0 3 : ℝ) ≤ integralMatrix 0 3 := by
  have hc : (candidateMatrixQ 0 3 : ℝ) = (134673/5000000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 0 3 = ∫ t in (12/5 : ℝ)..(5/2 : ℝ), tableKernel 0 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 0) volume (12/5 : ℝ) (49/20 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 0) volume (49/20 : ℝ) (5/2 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (134673/5000000 : ℝ) ≤ (3360877203/250000000000 : ℝ) + (13491091189/1000000000000 : ℝ) := by norm_num
  linarith

end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_0_3
