import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit

/-!
# Feed 1122 split of `Burst9Matrix.entry_1_1`

Source: Wu 2004, arXiv 0705.1652, display 7.1, kernel Xi2 of display 3.22, page 15; matrix `A` on page 31.
The parent asks that the truncated Maple value `255908/10^7` be a lower bound for
`a_{2,2} = ∫ tableKernel 1` over the grid panel `[11/5, 23/10]`. The split cuts the panel at
its midpoint `9/4` by additivity of the interval integral. The two half panel bounds were computed
in double precision Gauss Legendre quadrature with breakpoints at every window endpoint,
whole panel value 0.025590860759, margin 6.076e-08, shared between the halves.
This file does not import `Burst9Matrix`, to avoid a cycle.
The certified bound is a cubic Taylor expansion of the reduced kernel `Fl = 5 t * tableKernel 1` at each
half panel midpoint, with a Lagrange remainder from a lower bound on the fourth derivative, exact
evaluation of the polynomial-over-`t` integral, and decimal enclosures for the remaining logarithms.
It follows `Feed1122_Burst9Matrix_entry_0_2` with the row-1 parameters of `tableParams 1`
and the panel `[11/5, 23/10]`, and it imports the shared toolkit of
`Feed1122_Burst9Matrix_entry_5_0_p2_kit` (`log_enclosure`, `sigma_lower_bound`, `sigma_upper_bound`,
`sigma_3_5_4_bounds_exact`, `sigma0_hasDerivAt`, `hasDerivAt_sigma0'`), whose closure is sorry free.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_1

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Wu04Functional
open LeanLab.ChenDoubleSieve.Wu04Integral (sigma sigma0 logLower logUpper)
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit
open scoped Topology

/-- Row-1 product `P = (s-1)(sp-1)(k1-1)(k2-1)(k3-1)` from `tableParams 1`
`(s, sp, k1, k2, k3) = (23/10, 9/2, 177/50, 72/25, 243/100)`. -/
theorem row1_P_eq :
    ((23/10 : ℝ) - 1) * ((9/2 : ℝ) - 1) * ((177/50 : ℝ) - 1) * ((72/25 : ℝ) - 1) *
        ((243/100 : ℝ) - 1) = (77674597/2500000 : ℝ) := by
  norm_num

/-- The nine auxiliary endpoints `alpha (tableParams 1)`, whose active windows below
`alpha 1 = 5/2` are `alpha 4`, `alpha 2`, `alpha 0` and `alpha 7`. -/
theorem row1_alpha :
    alpha (tableParams ⟨1, by norm_num⟩) =
      ![77/50, 5/2, 71/46, 31/16, 89/54, 11/8, 4387/3186, 1573/944, 1573/1200] := by
  funext j
  fin_cases j <;> norm_num [alpha, tableParams]

/-- On the open panel `]11/5, 23/10[` the row-1 `Xi2` kernel is the base term plus the three
windows with `1/(5t)` below `a₁ = sp - 2 = 5/2` and the window ending at `a₁` with denominator `q`:
the first piece `ind (a₁) 3` is disjoint from the panel, and the five `q`-windows that end at or
below `a₇` are likewise disjoint. -/
theorem Xi2_1_1_eq {t : ℝ} (h1 : (11/5 : ℝ) ≤ t) (h2 : t ≤ (23/10 : ℝ)) :
    Xi2 (tableParams ⟨1, by norm_num⟩) t =
      Wu04Integral.sigma0 t / (5 * t) * log (1024 / (77674597/2500000 : ℝ)) +
        log ((t + 1) / ((143/100 : ℝ) * ((7/2 : ℝ) - t))) / (5 * t) +
        log ((t + 1) / ((13/10 : ℝ) * ((7/2 : ℝ) - t))) / (5 * t) +
        log ((t + 1) ^ 2 / (5969/1250 : ℝ)) / (5 * t) +
        log ((7/2 : ℝ) - t) / (5 * t * (1 - t / (9/2 : ℝ))) := by
  have n0 : ¬ (((5/2 : ℝ) : ℝ) ≤ t ∧ t ≤ 3) := by
    intro hc; linarith [hc.1, h2]
  have n1 : ¬ (((1573/1200 : ℝ) : ℝ) ≤ t ∧ t ≤ (77/50 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2, h1]
  have p2 : ((89/54 : ℝ) : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := by constructor <;> linarith
  have p3 : ((71/46 : ℝ) : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := by constructor <;> linarith
  have p4 : ((77/50 : ℝ) : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := by constructor <;> linarith
  have n5 : ¬ (((4387/3186 : ℝ) : ℝ) ≤ t ∧ t ≤ (89/54 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2, h1]
  have n6 : ¬ (((89/54 : ℝ) : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2, h1]
  have n7 : ¬ (((11/8 : ℝ) : ℝ) ≤ t ∧ t ≤ (1573/944 : ℝ)) := by
    intro hc; linarith [hc.1, hc.2, h1]
  have p8 : ((1573/944 : ℝ) : ℝ) ≤ t ∧ t ≤ (5/2 : ℝ) := by constructor <;> linarith
  simp only [Xi2, ind, alpha, tableParams]
  norm_num
  simp only [if_neg n0, if_neg n1, if_pos p2, if_pos p3, if_pos p4, if_neg n5, if_neg n6,
    if_neg n7, if_pos p8]
  ring_nf

/-- `tableKernel 1` is the row-1 `Xi2` kernel. -/
theorem tableKernel_1_eq (t : ℝ) : tableKernel 1 t = Xi2 (tableParams ⟨1, by norm_num⟩) t := by
  simp [tableKernel]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 2 is interval integrable on the panel
`[11/5, 23/10]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 1) volume (11/5 : ℝ) (23/10 : ℝ) := by
  have h := LeanLab.ChenDoubleSieve.Burst8P2.table_kernel_integrable
    (i := ⟨1, by norm_num⟩)
  exact h.mono_set (Set.uIcc_subset_uIcc
    (by rw [Set.mem_uIcc]; norm_num)
    (by rw [Set.mem_uIcc]; norm_num))

/-! ## Decimal enclosures of the logarithms -/

/-- Two-sided decimal enclosure of `log (129/40)`. -/
private theorem log_129_40_bounds :
    (1.1709329502 : ℝ) ≤ log (129/40) ∧ log (129/40) ≤ (1.1709329503 : ℝ) := by
  have hkey : log (129/40 : ℝ) = log 3 + log (43/40 : ℝ) := by
    rw [show (129/40 : ℝ) = 3 * (43/40) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have h := log_enclosure (y := (43/40 : ℝ)) (x := (3/83 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 4
  constructor
  · rw [hkey]; linarith [h.1, log_three_bounds.1]
  · rw [hkey]; linarith [h.2, log_three_bounds.2]

/-- Two-sided decimal enclosure of `log (131/40)`. -/
private theorem log_131_40_bounds :
    (1.1863178690 : ℝ) ≤ log (131/40) ∧ log (131/40) ≤ (1.1863178691 : ℝ) := by
  have hkey : log (131/40 : ℝ) = log 3 + log (131/120 : ℝ) := by
    rw [show (131/40 : ℝ) = 3 * (131/120) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have h := log_enclosure (y := (131/120 : ℝ)) (x := (11/251 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · rw [hkey]; linarith [h.1, log_three_bounds.1]
  · rw [hkey]; linarith [h.2, log_three_bounds.2]

/-- Two-sided decimal enclosure of `log (51/40)`. -/
private theorem log_51_40_bounds :
    (0.2429461786 : ℝ) ≤ log (51/40) ∧ log (51/40) ≤ (0.2429461787 : ℝ) := by
  have h := log_enclosure (y := (51/40 : ℝ)) (x := (11/91 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (49/40)`. -/
private theorem log_49_40_bounds :
    (0.2029408439 : ℝ) ≤ log (49/40) ∧ log (49/40) ≤ (0.2029408440 : ℝ) := by
  have h := log_enclosure (y := (49/40 : ℝ)) (x := (9/89 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (169/120)`. -/
private theorem log_169_120_bounds :
    (0.3424069721 : ℝ) ≤ log (169/120) ∧ log (169/120) ≤ (0.3424069722 : ℝ) := by
  have h := log_enclosure (y := (169/120 : ℝ)) (x := (49/289 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (57/40)`. -/
private theorem log_57_40_bounds :
    (0.3541718137 : ℝ) ≤ log (57/40) ∧ log (57/40) ≤ (0.3541718138 : ℝ) := by
  have h := log_enclosure (y := (57/40 : ℝ)) (x := (17/97 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 8
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (1024 / (77674597/2500000))`. -/
private theorem log_c_bounds :
    (3.495234270 : ℝ) ≤ log (1024 / (77674597/2500000)) ∧
      log (1024 / (77674597/2500000)) ≤ (3.495234271 : ℝ) := by
  have h1 : log (1024 / (77674597/2500000) : ℝ) = log (2 ^ 5) + log (80000000/77674597) := by
    rw [show (1024 / (77674597/2500000) : ℝ) = 2 ^ 5 * (80000000/77674597) by norm_num,
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (1024 / (77674597/2500000) : ℝ) = 5 * log 2 + log (80000000/77674597 : ℝ) := by
    rw [h1, Real.log_pow]
    push_cast
    ring
  have h := log_enclosure (y := (80000000/77674597 : ℝ)) (x := (2325403/157674597 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1]
  · rw [hkey]; linarith [h.2, log_two_bounds.2]

/-- Two-sided decimal enclosure of `log (11096371/1250000)`. -/
private theorem log_const_bounds :
    (2.183474566 : ℝ) ≤ log (11096371/1250000) ∧ log (11096371/1250000) ≤ (2.183474567 : ℝ) := by
  have h1 : log (11096371/1250000 : ℝ) = log (2 ^ 3) + log (11096371/10000000) := by
    rw [show (11096371/1250000 : ℝ) = 2 ^ 3 * (11096371/10000000) by norm_num,
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (11096371/1250000 : ℝ) = 3 * log 2 + log (11096371/10000000 : ℝ) := by
    rw [h1, Real.log_pow]
    push_cast
    ring
  have h := log_enclosure (y := (11096371/10000000 : ℝ)) (x := (1096371/21096371 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1]
  · rw [hkey]; linarith [h.2, log_two_bounds.2]

/-- Two-sided decimal enclosure of `log (45/44)`. -/
private theorem log_45_44_bounds :
    (0.0224728558 : ℝ) ≤ log (45/44) ∧ log (45/44) ≤ (0.0224728559 : ℝ) := by
  have h := log_enclosure (y := (45/44 : ℝ)) (x := (1/89 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (46/45)`. -/
private theorem log_46_45_bounds :
    (0.0219789067 : ℝ) ≤ log (46/45) ∧ log (46/45) ≤ (0.0219789068 : ℝ) := by
  have h := log_enclosure (y := (46/45 : ℝ)) (x := (1/91 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-! ## `sigma` and `sigma0` enclosures at the two half panel midpoints -/

private theorem sig_lo_1 : (0.079958520 : ℝ) ≤ sigma 3 (169/40) (129/40) := by
  have h := sigma_lower_bound (a := 3) (b := (169/40)) (c := (129/40)) (m := (209/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((169/40) : ℝ) - 1 = (129/40) by norm_num] at h
  rw [show ((169/40) : ℝ) / 3 = (169/120 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (129/40)) (m := (209/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_129_40_bounds
  have hB := log_169_120_bounds
  have hAB1 : (1.1709329502 * 0.3424069721 : ℝ) ≤ log (129/40) * 0.3424069721 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num)
  have hAB2 : log (129/40) * (0.3424069721 : ℝ) ≤ log (129/40) * log (169/120) :=
    mul_le_mul_of_nonneg_left hB.1 (by linarith [hA.1])
  have hAB : (1.1709329502 * 0.3424069721 : ℝ) ≤ log (129/40) * log (169/120) :=
    le_trans hAB1 hAB2
  linarith [h, hAB, hA.1, hA.2, hB.1, hB.2, log_two_bounds.1, log_two_bounds.2]

private theorem sig_hi_1 : sigma 3 (169/40) (129/40) ≤ (0.079958538 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := (169/40)) (c := (129/40)) (m := (209/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((169/40) : ℝ) - 1 = (129/40) by norm_num] at h
  rw [show ((169/40) : ℝ) / 3 = (169/120 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (129/40)) (m := (209/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_129_40_bounds
  have hB := log_169_120_bounds
  have hAB1 : log (129/40) * log (169/120) ≤ log (129/40) * (0.3424069722 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by linarith [hA.1])
  have hAB2 : log (129/40) * (0.3424069722 : ℝ) ≤ (1.1709329503 * 0.3424069722 : ℝ) :=
    mul_le_mul_of_nonneg_right hA.2 (by norm_num)
  have hAB : log (129/40) * log (169/120) ≤ (1.1709329503 * 0.3424069722 : ℝ) :=
    le_trans hAB1 hAB2
  linarith [h, hAB, hA.1, hA.2, hB.1, hB.2, log_two_bounds.1, log_two_bounds.2]

private theorem sig_lo_2 : (0.085316870 : ℝ) ≤ sigma 3 (171/40) (131/40) := by
  have h := sigma_lower_bound (a := 3) (b := (171/40)) (c := (131/40)) (m := (211/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((171/40) : ℝ) - 1 = (131/40) by norm_num] at h
  rw [show ((171/40) : ℝ) / 3 = (57/40 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (131/40)) (m := (211/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_131_40_bounds
  have hB := log_57_40_bounds
  have hAB1 : (1.1863178690 * 0.3541718137 : ℝ) ≤ log (131/40) * 0.3541718137 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num)
  have hAB2 : log (131/40) * (0.3541718137 : ℝ) ≤ log (131/40) * log (57/40) :=
    mul_le_mul_of_nonneg_left hB.1 (by linarith [hA.1])
  have hAB : (1.1863178690 * 0.3541718137 : ℝ) ≤ log (131/40) * log (57/40) :=
    le_trans hAB1 hAB2
  linarith [h, hAB, hA.1, hA.2, hB.1, hB.2, log_two_bounds.1, log_two_bounds.2]

private theorem sig_hi_2 : sigma 3 (171/40) (131/40) ≤ (0.085316887 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := (171/40)) (c := (131/40)) (m := (211/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((171/40) : ℝ) - 1 = (131/40) by norm_num] at h
  rw [show ((171/40) : ℝ) / 3 = (57/40 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (131/40)) (m := (211/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_131_40_bounds
  have hB := log_57_40_bounds
  have hAB1 : log (131/40) * log (57/40) ≤ log (131/40) * (0.3541718138 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by linarith [hA.1])
  have hAB2 : log (131/40) * (0.3541718138 : ℝ) ≤ (1.1863178691 * 0.3541718138 : ℝ) :=
    mul_le_mul_of_nonneg_right hA.2 (by norm_num)
  have hAB : log (131/40) * log (57/40) ≤ (1.1863178691 * 0.3541718138 : ℝ) :=
    le_trans hAB1 hAB2
  linarith [h, hAB, hA.1, hA.2, hB.1, hB.2, log_two_bounds.1, log_two_bounds.2]

private theorem sig0_lo_1 : (0.09653251 : ℝ) ≤ sigma0 (89/40) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.079958520 : ℝ) ≤ sigma 3 ((89/40 : ℝ) + 2) ((89/40 : ℝ) + 1) := by
    rw [show (89/40 : ℝ) + 2 = 169/40 by norm_num,
      show (89/40 : ℝ) + 1 = 129/40 by norm_num]
    exact sig_lo_1
  have hspos : (0 : ℝ) ≤ (0.079958520 : ℝ) := by norm_num
  have h1 : (0.09653251 : ℝ) ≤ (0.079958520 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.079958520 : ℝ) / (0.828306585 : ℝ) ≤ (0.079958520 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.079958520 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 ((89/40 : ℝ) + 2) ((89/40 : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_1 : sigma0 (89/40) ≤ (0.09653255 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 ((89/40 : ℝ) + 2) ((89/40 : ℝ) + 1) ≤ (0.079958538 : ℝ) := by
    rw [show (89/40 : ℝ) + 2 = 169/40 by norm_num,
      show (89/40 : ℝ) + 1 = 129/40 by norm_num]
    exact sig_hi_1
  have hspos : (0 : ℝ) ≤ (0.079958538 : ℝ) := by norm_num
  have h1 : sigma 3 ((89/40 : ℝ) + 2) ((89/40 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.079958538 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.079958538 : ℝ) / (1 - sigma 3 5 4) ≤ (0.079958538 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.079958538 : ℝ) / (0.828306575 : ℝ) ≤ (0.09653255 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_lo_2 : (0.10300155 : ℝ) ≤ sigma0 (91/40) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.085316870 : ℝ) ≤ sigma 3 ((91/40 : ℝ) + 2) ((91/40 : ℝ) + 1) := by
    rw [show (91/40 : ℝ) + 2 = 171/40 by norm_num,
      show (91/40 : ℝ) + 1 = 131/40 by norm_num]
    exact sig_lo_2
  have hspos : (0 : ℝ) ≤ (0.085316870 : ℝ) := by norm_num
  have h1 : (0.10300155 : ℝ) ≤ (0.085316870 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.085316870 : ℝ) / (0.828306585 : ℝ) ≤ (0.085316870 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.085316870 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 ((91/40 : ℝ) + 2) ((91/40 : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_2 : sigma0 (91/40) ≤ (0.10300159 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 ((91/40 : ℝ) + 2) ((91/40 : ℝ) + 1) ≤ (0.085316887 : ℝ) := by
    rw [show (91/40 : ℝ) + 2 = 171/40 by norm_num,
      show (91/40 : ℝ) + 1 = 131/40 by norm_num]
    exact sig_hi_2
  have hspos : (0 : ℝ) ≤ (0.085316887 : ℝ) := by norm_num
  have h1 : sigma 3 ((91/40 : ℝ) + 2) ((91/40 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.085316887 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.085316887 : ℝ) / (1 - sigma 3 5 4) ≤ (0.085316887 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.085316887 : ℝ) / (0.828306575 : ℝ) ≤ (0.10300159 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)
private theorem int_one_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (1 : ℝ) / x) = log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ Real.log x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Real.differentiableAt_log (ne_of_gt (lt_of_lt_of_le ha hx.1))
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hint : IntervalIntegrable (deriv Real.log) volume a b := by
    have hd : deriv Real.log = fun x : ℝ => x⁻¹ := funext fun x => Real.deriv_log x
    rw [hd]
    exact hcont.intervalIntegrable
  calc (∫ x in a..b, (1 : ℝ) / x) = ∫ x in a..b, deriv Real.log x := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [Real.deriv_log, one_div]
    _ = Real.log b - Real.log a := intervalIntegral.integral_deriv_eq_sub hderiv hint
    _ = log (b / a) := by rw [log_div (ne_of_gt hb) (ne_of_gt ha)]
/-- The quartic envelope divided by `t` integrates in closed form. -/
private theorem integral_envelope {a b m X B C D E : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (X + B * (t - m) + C * (t - m) ^ 2 + D * (t - m) ^ 3 +
        E * (t - m) ^ 4) / t) =
      (X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * log (b / a) +
        (B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * (b - a) +
        (C - 3 * D * m + 6 * E * m ^ 2) * (b ^ 2 - a ^ 2) / 2 +
        (D - 4 * E * m) * (b ^ 3 - a ^ 3) / 3 + E * (b ^ 4 - a ^ 4) / 4 := by
  have hmem : ∀ t ∈ uIcc a b, 0 < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ => (X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * log s +
        (B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * s +
        (C - 3 * D * m + 6 * E * m ^ 2) * s ^ 2 / 2 +
        (D - 4 * E * m) * s ^ 3 / 3 + E * s ^ 4 / 4)
        ((X + B * (t - m) + C * (t - m) ^ 2 + D * (t - m) ^ 3 + E * (t - m) ^ 4) / t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hmem t ht)
    have hl : HasDerivAt (fun s : ℝ => (X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * log s)
        ((X - B * m + C * m ^ 2 - D * m ^ 3 + E * m ^ 4) * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul _
    have h1 : HasDerivAt (fun s : ℝ => (B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * s)
        ((B - 2 * C * m + 3 * D * m ^ 2 - 4 * E * m ^ 3) * 1) t :=
      (hasDerivAt_id t).const_mul _
    have h2 : HasDerivAt (fun s : ℝ => (C - 3 * D * m + 6 * E * m ^ 2) * s ^ 2 / 2)
        ((C - 3 * D * m + 6 * E * m ^ 2) * (2 * t ^ (2 - 1) * 1) / 2) t :=
      (((hasDerivAt_id t).pow 2).const_mul _).div_const 2
    have h3 : HasDerivAt (fun s : ℝ => (D - 4 * E * m) * s ^ 3 / 3)
        ((D - 4 * E * m) * (3 * t ^ (3 - 1) * 1) / 3) t :=
      (((hasDerivAt_id t).pow 3).const_mul _).div_const 3
    have h4 : HasDerivAt (fun s : ℝ => E * s ^ 4 / 4) (E * (4 * t ^ (4 - 1) * 1) / 4) t :=
      (((hasDerivAt_id t).pow 4).const_mul _).div_const 4
    have hmain := (((hl.add h1).add h2).add h3).add h4
    refine hmain.congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ =>
      (X + B * (t - m) + C * (t - m) ^ 2 + D * (t - m) ^ 3 + E * (t - m) ^ 4) / t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (hmem t ht))
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [log_div (ne_of_gt (hmem b (right_mem_uIcc))) (ne_of_gt (hmem a (left_mem_uIcc)))]
  ring
/-- The derivative of a shifted quartic. -/
private theorem hasDerivAt_shift4 (A B C D E c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c) + C * (y - c) ^ 2 + D * (y - c) ^ 3 +
        E * (y - c) ^ 4)
      (B + 2 * C * (s - c) + 3 * D * (s - c) ^ 2 + 4 * E * (s - c) ^ 3) s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have e2 : HasDerivAt (fun y : ℝ => C * (y - c) ^ 2) (C * (2 * (s - c) ^ (2 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 2).const_mul C
  have e3 : HasDerivAt (fun y : ℝ => D * (y - c) ^ 3) (D * (3 * (s - c) ^ (3 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 3).const_mul D
  have e4 : HasDerivAt (fun y : ℝ => E * (y - c) ^ 4) (E * (4 * (s - c) ^ (4 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 4).const_mul E
  have h := (((e0.add e1).add e2).add e3).add e4
  refine h.congr_deriv ?_
  ring
/-- The derivative of a shifted cubic. -/
private theorem hasDerivAt_shift3 (A B C D c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c) + C * (y - c) ^ 2 + D * (y - c) ^ 3)
      (B + 2 * C * (s - c) + 3 * D * (s - c) ^ 2) s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have e2 : HasDerivAt (fun y : ℝ => C * (y - c) ^ 2) (C * (2 * (s - c) ^ (2 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 2).const_mul C
  have e3 : HasDerivAt (fun y : ℝ => D * (y - c) ^ 3) (D * (3 * (s - c) ^ (3 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 3).const_mul D
  have h := ((e0.add e1).add e2).add e3
  refine h.congr_deriv ?_
  ring
/-- The derivative of a shifted quadratic. -/
private theorem hasDerivAt_shift2 (A B C c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c) + C * (y - c) ^ 2) (B + 2 * C * (s - c)) s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have e2 : HasDerivAt (fun y : ℝ => C * (y - c) ^ 2) (C * (2 * (s - c) ^ (2 - 1) * 1)) s :=
    (((hasDerivAt_id s).sub_const c).pow 2).const_mul C
  have h := (e0.add e1).add e2
  refine h.congr_deriv ?_
  ring
/-- The derivative of a shifted linear function. -/
private theorem hasDerivAt_shift1 (A B c s : ℝ) :
    HasDerivAt (fun y : ℝ => A + B * (y - c)) B s := by
  have e0 : HasDerivAt (fun _ : ℝ => A) 0 s := hasDerivAt_const s A
  have e1 : HasDerivAt (fun y : ℝ => B * (y - c)) (B * 1) s :=
    ((hasDerivAt_id s).sub_const c).const_mul B
  have h := e0.add e1
  refine h.congr_deriv ?_
  ring
/-- A function with nonnegative derivative on `(c,d)` and value `0` at the left endpoint is
nonnegative. -/
private theorem sign_ge_of_left {g g1 : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : ∀ s ∈ Icc c d, HasDerivAt g (g1 s) s) (hpos : ∀ s ∈ Ioo c d, 0 ≤ g1 s)
    (hc : g c = 0) : ∀ s ∈ Icc c d, 0 ≤ g s := by
  have hmono : MonotoneOn g (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
    · intro s hs
      exact (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
      exact hpos s hs
  intro s hs
  have h := hmono (left_mem_Icc.mpr hcd.le) hs (mem_Icc.mp hs).1
  linarith [hc]
/-- A function with nonnegative derivative on `(c,d)` and value `0` at the right endpoint is
nonpositive. -/
private theorem sign_le_of_right {g g1 : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : ∀ s ∈ Icc c d, HasDerivAt g (g1 s) s) (hpos : ∀ s ∈ Ioo c d, 0 ≤ g1 s)
    (hd : g d = 0) : ∀ s ∈ Icc c d, g s ≤ 0 := by
  have hmono : MonotoneOn g (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
    · intro s hs
      exact (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
      exact hpos s hs
  intro s hs
  have h := hmono hs (right_mem_Icc.mpr hcd.le) (mem_Icc.mp hs).2
  linarith [hd]
/-- A function with nonpositive derivative on `(c,d)` and value `0` at the right endpoint is
nonnegative. -/
private theorem sign_ge_of_right {g g1 : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : ∀ s ∈ Icc c d, HasDerivAt g (g1 s) s) (hneg : ∀ s ∈ Ioo c d, g1 s ≤ 0)
    (hd : g d = 0) : ∀ s ∈ Icc c d, 0 ≤ g s := by
  have hmono : MonotoneOn (fun y : ℝ => -g y) (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
    · intro s hs
      exact (hg s hs).neg.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).neg.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hd : deriv (fun y : ℝ => -g y) s = -(g1 s) :=
        (hg s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).neg.deriv
      rw [hd]
      linarith [hneg s hs]
  intro s hs
  have h := hmono hs (right_mem_Icc.mpr hcd.le) (mem_Icc.mp hs).2
  have h3 : (fun y : ℝ => -g y) s ≤ (fun y : ℝ => -g y) d := h
  simp only [Pi.neg_apply] at h3
  linarith
/-- **Cubic Taylor bound with a Lagrange remainder.** If `F` has four derivatives on `[a,b]` with
witnesses `F1, F2, F3, F4` and `L ≤ F4` there, then `F` dominates its cubic Taylor polynomial at
the interior point `m` plus `L/24 (t-m)^4` on the whole interval. -/
private theorem taylor_cubic_lower {F F1 F2 F3 F4 : ℝ → ℝ} {a b m L : ℝ}
    (hab : a < b) (ham : a < m) (hmb : m < b)
    (d1 : ∀ t ∈ Icc a b, HasDerivAt F (F1 t) t)
    (d2 : ∀ t ∈ Icc a b, HasDerivAt F1 (F2 t) t)
    (d3 : ∀ t ∈ Icc a b, HasDerivAt F2 (F3 t) t)
    (d4 : ∀ t ∈ Icc a b, HasDerivAt F3 (F4 t) t)
    (hL : ∀ t ∈ Icc a b, L ≤ F4 t) :
    ∀ t ∈ Icc a b,
      F m + F1 m * (t - m) + F2 m / 2 * (t - m) ^ 2 + F3 m / 6 * (t - m) ^ 3 +
        L / 24 * (t - m) ^ 4 ≤ F t := by
  have hD0 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F y - (F m + F1 m * (y - m) + F2 m / 2 * (y - m) ^ 2 +
        F3 m / 6 * (y - m) ^ 3 + L / 24 * (y - m) ^ 4))
      (F1 s - (F1 m + 2 * (F2 m / 2) * (s - m) + 3 * (F3 m / 6) * (s - m) ^ 2 +
        4 * (L / 24) * (s - m) ^ 3)) s := by
    intro s hs
    exact (d1 s hs).sub (hasDerivAt_shift4 (F m) (F1 m) (F2 m / 2) (F3 m / 6) (L / 24) m s)
  have hD1 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F1 y - (F1 m + 2 * (F2 m / 2) * (y - m) + 3 * (F3 m / 6) * (y - m) ^ 2 +
        4 * (L / 24) * (y - m) ^ 3))
      (F2 s - (F2 m + 2 * (F3 m / 2) * (s - m) + 3 * (L / 6) * (s - m) ^ 2)) s := by
    intro s hs
    have h := (d2 s hs).sub (hasDerivAt_shift3 (F1 m) (2 * (F2 m / 2)) (3 * (F3 m / 6))
      (4 * (L / 24)) m s)
    refine h.congr_deriv ?_
    ring
  have hD2 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F2 y - (F2 m + 2 * (F3 m / 2) * (y - m) + 3 * (L / 6) * (y - m) ^ 2))
      (F3 s - (F3 m + 2 * (L / 2) * (s - m))) s := by
    intro s hs
    have h := (d3 s hs).sub (hasDerivAt_shift2 (F2 m) (2 * (F3 m / 2)) (3 * (L / 6)) m s)
    refine h.congr_deriv ?_
    ring
  have hD3 : ∀ s ∈ Icc a b, HasDerivAt
      (fun y : ℝ => F3 y - (F3 m + 2 * (L / 2) * (y - m))) (F4 s - L) s := by
    intro s hs
    have h := (d4 s hs).sub (hasDerivAt_shift1 (F3 m) (2 * (L / 2)) m s)
    refine h.congr_deriv ?_
    ring
  have step3 : ∀ s ∈ Icc a b, 0 ≤ F4 s - L := fun s hs => by linarith [hL s hs]
  have hsubR : ∀ s ∈ Icc m b, s ∈ Icc a b := fun s hs =>
    ⟨le_trans ham.le (mem_Icc.mp hs).1, (mem_Icc.mp hs).2⟩
  have hsubL : ∀ s ∈ Icc a m, s ∈ Icc a b := fun s hs =>
    ⟨(mem_Icc.mp hs).1, le_trans (mem_Icc.mp hs).2 hmb.le⟩
  have right : ∀ t ∈ Icc m b,
      F m + F1 m * (t - m) + F2 m / 2 * (t - m) ^ 2 + F3 m / 6 * (t - m) ^ 3 +
        L / 24 * (t - m) ^ 4 ≤ F t := by
    intro t ht
    have s3 : ∀ s ∈ Icc m b, 0 ≤ F3 s - (F3 m + 2 * (L / 2) * (s - m)) :=
      sign_ge_of_left hmb (fun s hs => hD3 s (hsubR s hs))
        (fun s hs => step3 s (hsubR s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)) (by ring)
    have s2 : ∀ s ∈ Icc m b,
        0 ≤ F2 s - (F2 m + 2 * (F3 m / 2) * (s - m) + 3 * (L / 6) * (s - m) ^ 2) :=
      sign_ge_of_left hmb (fun s hs => hD2 s (hsubR s hs))
        (fun s hs => s3 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have s1 : ∀ s ∈ Icc m b,
        0 ≤ F1 s - (F1 m + 2 * (F2 m / 2) * (s - m) + 3 * (F3 m / 6) * (s - m) ^ 2 +
          4 * (L / 24) * (s - m) ^ 3) :=
      sign_ge_of_left hmb (fun s hs => hD1 s (hsubR s hs))
        (fun s hs => s2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have h := sign_ge_of_left hmb (fun s hs => hD0 s (hsubR s hs))
      (fun s hs => s1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring) t ht
    linarith
  have left : ∀ t ∈ Icc a m,
      F m + F1 m * (t - m) + F2 m / 2 * (t - m) ^ 2 + F3 m / 6 * (t - m) ^ 3 +
        L / 24 * (t - m) ^ 4 ≤ F t := by
    intro t ht
    have s3le : ∀ s ∈ Icc a m, F3 s - (F3 m + 2 * (L / 2) * (s - m)) ≤ 0 :=
      sign_le_of_right ham (fun s hs => hD3 s (hsubL s hs))
        (fun s hs => step3 s (hsubL s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)) (by ring)
    have s2 : ∀ s ∈ Icc a m,
        0 ≤ F2 s - (F2 m + 2 * (F3 m / 2) * (s - m) + 3 * (L / 6) * (s - m) ^ 2) :=
      sign_ge_of_right ham (fun s hs => hD2 s (hsubL s hs))
        (fun s hs => s3le s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have s1le : ∀ s ∈ Icc a m,
        F1 s - (F1 m + 2 * (F2 m / 2) * (s - m) + 3 * (F3 m / 6) * (s - m) ^ 2 +
          4 * (L / 24) * (s - m) ^ 3) ≤ 0 :=
      sign_le_of_right ham (fun s hs => hD1 s (hsubL s hs))
        (fun s hs => s2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring)
    have h := sign_ge_of_right ham (fun s hs => hD0 s (hsubL s hs))
      (fun s hs => s1le s ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by ring) t ht
    linarith
  intro t ht
  rcases le_total m t with hmt | htm
  · exact right t ⟨hmt, (mem_Icc.mp ht).2⟩
  · exact left t ⟨(mem_Icc.mp ht).1, htm⟩

private theorem deriv_shift_log (a t : ℝ) (h : 0 < a - t) :
    HasDerivAt (fun s : ℝ => log (a - s)) (-1 / (a - t)) t := by
  have hh : HasDerivAt (fun s : ℝ => a - s) (-1) t := (hasDerivAt_id t).const_sub a
  have h2 := hh.log (ne_of_gt h)
  simpa using h2
private theorem deriv_shift_inv (a t : ℝ) (h : a - t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / (a - s)) (1 / (a - t) ^ 2) t := by
  have hh : HasDerivAt (fun s : ℝ => a - s) (-1) t := (hasDerivAt_id t).const_sub a
  have h3 := (hasDerivAt_const t (1 : ℝ)).div hh h
  refine h3.congr_deriv ?_
  field_simp
  ring
private theorem deriv_inv_add (c t : ℝ) (h : t + c ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / (s + c)) (-1 / (t + c) ^ 2) t := by
  have hh : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  have h3 := (hasDerivAt_const t (1 : ℝ)).div hh h
  refine h3.congr_deriv ?_
  field_simp
  ring
/-- The reduced kernel `F` of `tableKernel 1` on `[11/5, 23/10]`. -/
private theorem ker_hasDerivAt {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (77674597/2500000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (350/100 - s) + (450/100) * (log (350/100 - s) / (450/100 - s)) -
        log (11096371/1250000))
      (log (1024 / (77674597/2500000)) * (log ((t + 2) / 3) / (t + 1)) / (1 - sigma 3 5 4) +
        4 / (t + 1) + 2 / (350/100 - t) +
        (450/100) * (-1 / ((350/100 - t) * (450/100 - t)) +
          log (350/100 - t) / (450/100 - t) ^ 2)) t := by
  have hu : (0 : ℝ) < 350/100 - t := by linarith
  have hw : (0 : ℝ) < 450/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (350/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (450/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA : HasDerivAt (fun s : ℝ => log (1024 / (77674597/2500000)) * sigma0 s)
      (log (1024 / (77674597/2500000)) *
        ((log ((t + 2) / 3) / (t + 1)) / (1 - sigma 3 5 4))) t :=
    (sigma0_hasDerivAt ht hK).const_mul _
  have hlog1 : HasDerivAt (fun s : ℝ => log (s + 1)) (1 / (t + 1)) t := by
    have hh : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 := hh.log h1
    simpa using h2
  have hB : HasDerivAt (fun s : ℝ => 4 * log (s + 1)) (4 * (1 / (t + 1))) t := hlog1.const_mul 4
  have h3 : HasDerivAt (fun s : ℝ => 2 * log (350/100 - s)) (2 * (-1 / (350/100 - t))) t :=
    (deriv_shift_log (350/100) t hu).const_mul 2
  have hlogu : HasDerivAt (fun s : ℝ => log (350/100 - s)) (-1 / (350/100 - t)) t :=
    deriv_shift_log (350/100) t hu
  have hws : HasDerivAt (fun s : ℝ => 450/100 - s) (-1) t := (hasDerivAt_id t).const_sub (450/100)
  have hq : HasDerivAt (fun s : ℝ => log (350/100 - s) / (450/100 - s))
      (((-1 / (350/100 - t)) * (450/100 - t) - log (350/100 - t) * (-1)) /
        (450/100 - t) ^ 2) t := hlogu.div hws (ne_of_gt hw)
  have hD : HasDerivAt (fun s : ℝ => (450/100) * (log (350/100 - s) / (450/100 - s)))
      ((450/100) * (((-1 / (350/100 - t)) * (450/100 - t) - log (350/100 - t) * (-1)) /
        (450/100 - t) ^ 2)) t := hq.const_mul _
  have hE : HasDerivAt (fun _ : ℝ => log (11096371/1250000)) 0 t := hasDerivAt_const t _
  have hmain := ((((hA.add hB).sub h3).add hD).sub hE)
  refine hmain.congr_deriv ?_
  field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hw']
  ring
/-- `d/dt log((t+2)/3) = 1/(t+2)`. -/
private theorem deriv_log_third {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => log ((s + 2) / 3)) (1 / (t + 2)) t := by
  have hid : HasDerivAt (fun s : ℝ => (s + 2) / 3) (1 / 3) t := by
    have h := ((hasDerivAt_id t).add_const 2).div_const 3
    simpa using h
  have h := hid.log (by positivity : ((t + 2) / 3 : ℝ) ≠ 0)
  have hv : (1 / 3) / ((t + 2) / 3) = 1 / (t + 2) := by
    field_simp
  rw [hv] at h
  exact h
/-- Second derivative of `sigma 3 (t+2) (t+1)`. -/
private theorem deriv_S2 {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => (1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2)
      (1 / ((t + 2) ^ 2 * (t + 1) ^ 2) - 3 / ((t + 2) * (t + 1) ^ 2) +
        2 * log ((t + 2) / 3) / (t + 1) ^ 3) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (t + 2 : ℝ) ≠ 0 := by positivity
  have hp := (deriv_inv_add 2 t (by positivity : (t + 2 : ℝ) ≠ 0)).mul
    ((hasDerivAt_id t).add_const 1)
  have hN := hp.sub (deriv_log_third ht)
  have hD := ((hasDerivAt_id t).add_const 1).pow 2
  have h := hN.div hD (pow_ne_zero 2 h1)
  have z1 : (1 + 2 * t + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + 2 * t + t ^ 2 : ℝ) = (t + 1) ^ 2 := by ring
    rw [e]; positivity
  have z2 : (4 + 4 * t + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + 4 * t + t ^ 2 : ℝ) = (t + 2) ^ 2 := by ring
    rw [e]; positivity
  have z3 : (1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4 : ℝ) = (t + 1) ^ 4 := by ring
    rw [e]; positivity
  convert h using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [h1, h2, z1, z2, z3]
    ring
/-- Third derivative of `sigma 3 (t+2) (t+1)`. -/
private theorem deriv_S3 {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => 1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
        2 * log ((s + 2) / 3) / (s + 1) ^ 3)
      (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
        3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
        6 * log ((t + 2) / 3) / (t + 1) ^ 4) t := by
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (t + 2 : ℝ) ≠ 0 := by positivity
  have ha2 := ((hasDerivAt_id t).add_const 2).pow 2
  have hb2 := ((hasDerivAt_id t).add_const 1).pow 2
  have hb3 := ((hasDerivAt_id t).add_const 1).pow 3
  have hA := ha2.mul hb2
  have hB := ((hasDerivAt_id t).add_const 2).mul hb2
  have hT1 := (hasDerivAt_const t (1 : ℝ)).div hA (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h1))
  have hT2 := (hasDerivAt_const t (3 : ℝ)).div hB (mul_ne_zero h2 (pow_ne_zero 2 h1))
  have hT3 := (deriv_log_third ht).const_mul 2 |>.div hb3 (pow_ne_zero 3 h1)
  have hmain := (hT1.sub hT2).add hT3
  have y1 : ((1) * t ^ 8 + (12) * t ^ 7 + (62) * t ^ 6 + (180) * t ^ 5 + (321) * t ^ 4 + (360) * t ^ 3 + (248) * t ^ 2 + (96) * t + (16) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 8 + (12) * t ^ 7 + (62) * t ^ 6 + (180) * t ^ 5 + (321) * t ^ 4 + (360) * t ^ 3 + (248) * t ^ 2 + (96) * t + (16) : ℝ) = ((t + 2) ^ 2 * (t + 1) ^ 2) ^ 2 := by ring
    rw [e]; positivity
  have y2 : ((1) * t ^ 6 + (8) * t ^ 5 + (26) * t ^ 4 + (44) * t ^ 3 + (41) * t ^ 2 + (20) * t + (4) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 6 + (8) * t ^ 5 + (26) * t ^ 4 + (44) * t ^ 3 + (41) * t ^ 2 + (20) * t + (4) : ℝ) = ((t + 2) * (t + 1) ^ 2) ^ 2 := by ring
    rw [e]; positivity
  have y3 : ((1) * t ^ 6 + (6) * t ^ 5 + (15) * t ^ 4 + (20) * t ^ 3 + (15) * t ^ 2 + (6) * t + (1) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 6 + (6) * t ^ 5 + (15) * t ^ 4 + (20) * t ^ 3 + (15) * t ^ 2 + (6) * t + (1) : ℝ) = ((t + 1) ^ 3) ^ 2 := by ring
    rw [e]; positivity
  have y4 : ((1) * t ^ 5 + (8) * t ^ 4 + (25) * t ^ 3 + (38) * t ^ 2 + (28) * t + (8) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 5 + (8) * t ^ 4 + (25) * t ^ 3 + (38) * t ^ 2 + (28) * t + (8) : ℝ) = (t + 2) ^ 3 * (t + 1) ^ 2 := by ring
    rw [e]; positivity
  have y5 : ((1) * t ^ 5 + (7) * t ^ 4 + (19) * t ^ 3 + (25) * t ^ 2 + (16) * t + (4) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 5 + (7) * t ^ 4 + (19) * t ^ 3 + (25) * t ^ 2 + (16) * t + (4) : ℝ) = (t + 2) ^ 2 * (t + 1) ^ 3 := by ring
    rw [e]; positivity
  have y6 : ((1) * t ^ 4 + (6) * t ^ 3 + (13) * t ^ 2 + (12) * t + (4) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 4 + (6) * t ^ 3 + (13) * t ^ 2 + (12) * t + (4) : ℝ) = (t + 2) ^ 2 * (t + 1) ^ 2 := by ring
    rw [e]; positivity
  have y7 : ((1) * t ^ 4 + (5) * t ^ 3 + (9) * t ^ 2 + (7) * t + (2) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 4 + (5) * t ^ 3 + (9) * t ^ 2 + (7) * t + (2) : ℝ) = (t + 2) * (t + 1) ^ 3 := by ring
    rw [e]; positivity
  have y8 : ((1) * t ^ 4 + (4) * t ^ 3 + (6) * t ^ 2 + (4) * t + (1) : ℝ) ≠ 0 := by
    have e : ((1) * t ^ 4 + (4) * t ^ 3 + (6) * t ^ 2 + (4) * t + (1) : ℝ) = (t + 1) ^ 4 := by ring
    rw [e]; positivity
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [h1, h2, y1, y2, y3, y4, y5, y6, y7, y8]
    ring
/-- Second derivative of the reduced kernel. -/
private theorem ker_hasDerivAt2 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (77674597/2500000)) *
          (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) + 4 / (s + 1) + 2 / (350/100 - s) +
        (450/100) * (-1 / ((350/100 - s) * (450/100 - s)) +
          log (350/100 - s) / (450/100 - s) ^ 2))
      (log (1024 / (77674597/2500000)) *
          ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (t + 1) ^ 2 + 2 / (350/100 - t) ^ 2 +
        (450/100) * (-1 / ((350/100 - t) ^ 2 * (450/100 - t)) -
          2 / ((350/100 - t) * (450/100 - t) ^ 2) +
          2 * log (350/100 - t) / (450/100 - t) ^ 3)) t := by
  have hu : (0 : ℝ) < 350/100 - t := by linarith
  have hw : (0 : ℝ) < 450/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (350/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (450/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (hasDerivAt_sigma0' ht hK).const_mul (log (1024 / (77674597/2500000)))
  have hB := (deriv_inv_add 1 t (by positivity : (t + 1 : ℝ) ≠ 0)).const_mul 4
  have hC := (deriv_shift_inv (350/100) t hu').const_mul 2
  have hlogu := deriv_shift_log (350/100) t hu
  have hws : HasDerivAt (fun s : ℝ => 450/100 - s) (-1) t := (hasDerivAt_id t).const_sub (450/100)
  have hus : HasDerivAt (fun s : ℝ => 350/100 - s) (-1) t := (hasDerivAt_id t).const_sub (350/100)
  have hAw := hus.mul hws
  have hg1 := (hasDerivAt_const t (-1 : ℝ)).div hAw (mul_ne_zero hu' hw')
  have hw2 : HasDerivAt (fun s : ℝ => (450/100 - s) ^ 2)
      (↑2 * (450/100 - t) ^ (2 - 1) * -1) t := hws.pow 2
  have hg2 := hlogu.div hw2 (pow_ne_zero 2 hw')
  have hD := (hg1.add hg2).const_mul (450/100)
  have hmain := ((hA.add hB).add hC).add hD
  have pA : (350 - t * 100 : ℝ) ≠ 0 := by
    have e : (350 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((350/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (450 - t * 100 : ℝ) ≠ 0 := by
    have e : (450 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (122500 - t * 70000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (122500 - t * 70000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((350/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (202500 - t * 90000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (202500 - t * 90000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (91125000 - t * 60750000 + t ^ 2 * 13500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (91125000 - t * 60750000 + t ^ 2 * 13500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((450/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((450/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (157500 - t * 80000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (157500 - t * 80000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((350/100 - t) * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (70875000 - t * 51750000 + t ^ 2 * 12500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (70875000 - t * 51750000 + t ^ 2 * 12500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((350/100 - t) * (450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (55125000 - t * 43750000 + t ^ 2 * 11500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (55125000 - t * 43750000 + t ^ 2 * 11500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((350/100 - t) ^ 2 * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (19293750000 - t * 20825000000 + t ^ 2 * 8400000000 - t ^ 3 * 1500000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (19293750000 - t * 20825000000 + t ^ 2 * 8400000000 - t ^ 3 * 1500000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) ^ 3 * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) ^ 2 * (450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (31893750000 - t * 30375000000 + t ^ 2 * 10800000000 - t ^ 3 * 1700000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (31893750000 - t * 30375000000 + t ^ 2 * 10800000000 - t ^ 3 * 1700000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) * (450/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((350/100 - t) * (450/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((450/100 - t) ^ 2) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hw'))
  have pC : (1 + t : ℝ) ≠ 0 := by
    have e : (1 + t : ℝ) = ((t + 1)) := by ring
    rw [e]
    exact h1
  have pC2 : (1 + t * 2 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + t * 2 + t ^ 2 : ℝ) = ((t + 1) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h1
  have pC3 : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) ≠ 0 := by
    have e : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) = ((t + 1) ^ 3) := by ring
    rw [e]
    exact pow_ne_zero 3 h1
  have pC4 : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) = ((t + 1) ^ 4) := by ring
    rw [e]
    exact pow_ne_zero 4 h1
  have pD : (2 + t : ℝ) ≠ 0 := by
    have e : (2 + t : ℝ) = ((t + 2)) := by ring
    rw [e]
    exact h2'
  have pD2 : (4 + t * 4 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + t * 4 + t ^ 2 : ℝ) = ((t + 2) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h2'
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hu',
      pow_ne_zero 2 hw', pow_ne_zero 3 hu', pow_ne_zero 3 hw', pow_ne_zero 4 hw',
      pA, pB, pA2, pB2, pB3, pB4, pAB, pAB2, pA2B, pA3B, pA2B2, pAB3, pABsq, pB2sq, pC, pC2, pC3, pC4, pD, pD2]
    ring
/-- Third derivative of the reduced kernel. -/
private theorem ker_hasDerivAt3 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (77674597/2500000)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (350/100 - s) ^ 2 +
        (450/100) * (-1 / ((350/100 - s) ^ 2 * (450/100 - s)) -
          2 / ((350/100 - s) * (450/100 - s) ^ 2) +
          2 * log (350/100 - s) / (450/100 - s) ^ 3))
      (log (1024 / (77674597/2500000)) *
          (1 / ((t + 2) ^ 2 * (t + 1) ^ 2) - 3 / ((t + 2) * (t + 1) ^ 2) +
            2 * log ((t + 2) / 3) / (t + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (t + 1) ^ 3 + 4 / (350/100 - t) ^ 3 +
        (450/100) * (-2 / ((350/100 - t) ^ 3 * (450/100 - t)) -
          3 / ((350/100 - t) ^ 2 * (450/100 - t) ^ 2) -
          6 / ((350/100 - t) * (450/100 - t) ^ 3) +
          6 * log (350/100 - t) / (450/100 - t) ^ 4)) t := by
  have hu : (0 : ℝ) < 350/100 - t := by linarith
  have hw : (0 : ℝ) < 450/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (350/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (450/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (deriv_S2 ht).const_mul (log (1024 / (77674597/2500000))) |>.div_const
    (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 4 / (s + 1) ^ 2)
      ((0 * ((t + 1) ^ 2) - 4 * (↑2 * (t + 1) ^ (2 - 1) * 1)) / ((t + 1) ^ 2) ^ 2) t := by
    have hb2 : HasDerivAt (fun s : ℝ => (s + 1) ^ 2) (↑2 * (t + 1) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).add_const 1).pow 2
    exact (hasDerivAt_const t (4 : ℝ)).div hb2 (pow_ne_zero 2 h1)
  have hC : HasDerivAt (fun s : ℝ => 2 / (350/100 - s) ^ 2)
      ((0 * ((350/100 - t) ^ 2) - 2 * (↑2 * (350/100 - t) ^ (2 - 1) * -1)) /
        ((350/100 - t) ^ 2) ^ 2) t := by
    have hu2 : HasDerivAt (fun s : ℝ => (350/100 - s) ^ 2) (↑2 * (350/100 - t) ^ (2 - 1) * -1) t :=
      ((hasDerivAt_id t).const_sub (350/100)).pow 2
    exact (hasDerivAt_const t (2 : ℝ)).div hu2 (pow_ne_zero 2 hu')
  have hlogu := deriv_shift_log (350/100) t hu
  have hus : HasDerivAt (fun s : ℝ => 350/100 - s) (-1) t := (hasDerivAt_id t).const_sub (350/100)
  have hws : HasDerivAt (fun s : ℝ => 450/100 - s) (-1) t := (hasDerivAt_id t).const_sub (450/100)
  have hu2 : HasDerivAt (fun s : ℝ => (350/100 - s) ^ 2) (↑2 * (350/100 - t) ^ (2 - 1) * -1) t :=
    hus.pow 2
  have hw2 : HasDerivAt (fun s : ℝ => (450/100 - s) ^ 2) (↑2 * (450/100 - t) ^ (2 - 1) * -1) t :=
    hws.pow 2
  have hw3 : HasDerivAt (fun s : ℝ => (450/100 - s) ^ 3) (↑3 * (450/100 - t) ^ (3 - 1) * -1) t :=
    hws.pow 3
  have hA2 := hu2.mul hws
  have hB2 := hus.mul hw2
  have hg1 := (hasDerivAt_const t (-1 : ℝ)).div hA2 (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have hg2 := (hasDerivAt_const t (-2 : ℝ)).div hB2 (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have hw3' : HasDerivAt (fun s : ℝ => (450/100 - s) ^ 3) (↑3 * (450/100 - t) ^ (3 - 1) * -1) t := hw3
  have hg3 := (hlogu.const_mul 2).div hw3' (pow_ne_zero 3 hw')
  have hD := ((hg1.add hg2).add hg3).const_mul (450/100)
  have hmain := ((hA.sub hB).add hC).add hD
  have pA : (350 - t * 100 : ℝ) ≠ 0 := by
    have e : (350 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((350/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (450 - t * 100 : ℝ) ≠ 0 := by
    have e : (450 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (122500 - t * 70000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (122500 - t * 70000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((350/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (202500 - t * 90000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (202500 - t * 90000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (91125000 - t * 60750000 + t ^ 2 * 13500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (91125000 - t * 60750000 + t ^ 2 * 13500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((450/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((450/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (157500 - t * 80000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (157500 - t * 80000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((350/100 - t) * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (70875000 - t * 51750000 + t ^ 2 * 12500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (70875000 - t * 51750000 + t ^ 2 * 12500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((350/100 - t) * (450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (55125000 - t * 43750000 + t ^ 2 * 11500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (55125000 - t * 43750000 + t ^ 2 * 11500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((350/100 - t) ^ 2 * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (19293750000 - t * 20825000000 + t ^ 2 * 8400000000 - t ^ 3 * 1500000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (19293750000 - t * 20825000000 + t ^ 2 * 8400000000 - t ^ 3 * 1500000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) ^ 3 * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) ^ 2 * (450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (31893750000 - t * 30375000000 + t ^ 2 * 10800000000 - t ^ 3 * 1700000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (31893750000 - t * 30375000000 + t ^ 2 * 10800000000 - t ^ 3 * 1700000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) * (450/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((350/100 - t) * (450/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((450/100 - t) ^ 2) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hw'))
  have pC : (1 + t : ℝ) ≠ 0 := by
    have e : (1 + t : ℝ) = ((t + 1)) := by ring
    rw [e]
    exact h1
  have pC2 : (1 + t * 2 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + t * 2 + t ^ 2 : ℝ) = ((t + 1) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h1
  have pC3 : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) ≠ 0 := by
    have e : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) = ((t + 1) ^ 3) := by ring
    rw [e]
    exact pow_ne_zero 3 h1
  have pC4 : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) = ((t + 1) ^ 4) := by ring
    rw [e]
    exact pow_ne_zero 4 h1
  have pD : (2 + t : ℝ) ≠ 0 := by
    have e : (2 + t : ℝ) = ((t + 2)) := by ring
    rw [e]
    exact h2'
  have pD2 : (4 + t * 4 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + t * 4 + t ^ 2 : ℝ) = ((t + 2) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h2'
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hu',
      pow_ne_zero 2 hw', pow_ne_zero 3 hu', pow_ne_zero 3 hw', pow_ne_zero 4 hw',
      pA, pB, pA2, pB2, pB3, pB4, pAB, pAB2, pA2B, pA3B, pA2B2, pAB3, pABsq, pB2sq, pC, pC2, pC3, pC4, pD, pD2]
    ring
/-- Fourth derivative of the reduced kernel. -/
private theorem ker_hasDerivAt4 {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (77674597/2500000)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (350/100 - s) ^ 3 +
        (450/100) * (-2 / ((350/100 - s) ^ 3 * (450/100 - s)) -
          3 / ((350/100 - s) ^ 2 * (450/100 - s) ^ 2) -
          6 / ((350/100 - s) * (450/100 - s) ^ 3) +
          6 * log (350/100 - s) / (450/100 - s) ^ 4))
      (log (1024 / (77674597/2500000)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (t + 1) ^ 4 + 12 / (350/100 - t) ^ 4 +
        (450/100) * (-6 / ((350/100 - t) ^ 4 * (450/100 - t)) -
          8 / ((350/100 - t) ^ 3 * (450/100 - t) ^ 2) -
          12 / ((350/100 - t) ^ 2 * (450/100 - t) ^ 3) -
          24 / ((350/100 - t) * (450/100 - t) ^ 4) +
          24 * log (350/100 - t) / (450/100 - t) ^ 5)) t := by
  have hu : (0 : ℝ) < 350/100 - t := by linarith
  have hw : (0 : ℝ) < 450/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (350/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (450/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (deriv_S3 ht).const_mul (log (1024 / (77674597/2500000))) |>.div_const
    (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 8 / (s + 1) ^ 3)
      ((0 * ((t + 1) ^ 3) - 8 * (↑3 * (t + 1) ^ (3 - 1) * 1)) / ((t + 1) ^ 3) ^ 2) t := by
    have hb3 : HasDerivAt (fun s : ℝ => (s + 1) ^ 3) (↑3 * (t + 1) ^ (3 - 1) * 1) t :=
      ((hasDerivAt_id t).add_const 1).pow 3
    exact (hasDerivAt_const t (8 : ℝ)).div hb3 (pow_ne_zero 3 h1)
  have hC : HasDerivAt (fun s : ℝ => 4 / (350/100 - s) ^ 3)
      ((0 * ((350/100 - t) ^ 3) - 4 * (↑3 * (350/100 - t) ^ (3 - 1) * -1)) /
        ((350/100 - t) ^ 3) ^ 2) t := by
    have hu3 : HasDerivAt (fun s : ℝ => (350/100 - s) ^ 3) (↑3 * (350/100 - t) ^ (3 - 1) * -1) t :=
      ((hasDerivAt_id t).const_sub (350/100)).pow 3
    exact (hasDerivAt_const t (4 : ℝ)).div hu3 (pow_ne_zero 3 hu')
  have hlogu := deriv_shift_log (350/100) t hu
  have hus : HasDerivAt (fun s : ℝ => 350/100 - s) (-1) t := (hasDerivAt_id t).const_sub (350/100)
  have hws : HasDerivAt (fun s : ℝ => 450/100 - s) (-1) t := (hasDerivAt_id t).const_sub (450/100)
  have hu3 : HasDerivAt (fun s : ℝ => (350/100 - s) ^ 3) (↑3 * (350/100 - t) ^ (3 - 1) * -1) t :=
    hus.pow 3
  have hw2 : HasDerivAt (fun s : ℝ => (450/100 - s) ^ 2) (↑2 * (450/100 - t) ^ (2 - 1) * -1) t :=
    hws.pow 2
  have hw3 : HasDerivAt (fun s : ℝ => (450/100 - s) ^ 3) (↑3 * (450/100 - t) ^ (3 - 1) * -1) t :=
    hws.pow 3
  have hw4 : HasDerivAt (fun s : ℝ => (450/100 - s) ^ 4) (↑4 * (450/100 - t) ^ (4 - 1) * -1) t :=
    hws.pow 4
  have hP1 := hu3.mul hws
  have hP2 := (hus.pow 2).mul hw2
  have hP3 := hus.mul hw3
  have hg1 := (hasDerivAt_const t (-2 : ℝ)).div hP1 (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have hg2 := (hasDerivAt_const t (-3 : ℝ)).div hP2 (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have hg3 := (hasDerivAt_const t (-6 : ℝ)).div hP3 (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have hg4 := (hlogu.const_mul 6).div hw4 (pow_ne_zero 4 hw')
  have hD := (((hg1.add hg2).add hg3).add hg4).const_mul (450/100)
  have hmain := ((hA.add hB).add hC).add hD
  have pA : (350 - t * 100 : ℝ) ≠ 0 := by
    have e : (350 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((350/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (450 - t * 100 : ℝ) ≠ 0 := by
    have e : (450 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (122500 - t * 70000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (122500 - t * 70000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((350/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (202500 - t * 90000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (202500 - t * 90000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (91125000 - t * 60750000 + t ^ 2 * 13500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (91125000 - t * 60750000 + t ^ 2 * 13500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((450/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((450/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (157500 - t * 80000 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (157500 - t * 80000 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((350/100 - t) * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (70875000 - t * 51750000 + t ^ 2 * 12500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (70875000 - t * 51750000 + t ^ 2 * 12500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((350/100 - t) * (450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (55125000 - t * 43750000 + t ^ 2 * 11500000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (55125000 - t * 43750000 + t ^ 2 * 11500000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((350/100 - t) ^ 2 * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (19293750000 - t * 20825000000 + t ^ 2 * 8400000000 - t ^ 3 * 1500000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (19293750000 - t * 20825000000 + t ^ 2 * 8400000000 - t ^ 3 * 1500000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) ^ 3 * (450/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) ^ 2 * (450/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (31893750000 - t * 30375000000 + t ^ 2 * 10800000000 - t ^ 3 * 1700000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (31893750000 - t * 30375000000 + t ^ 2 * 10800000000 - t ^ 3 * 1700000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((350/100 - t) * (450/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (24806250000 - t * 25200000000 + t ^ 2 * 9550000000 - t ^ 3 * 1600000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((350/100 - t) * (450/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (41006250000 - t * 36450000000 + t ^ 2 * 12150000000 - t ^ 3 * 1800000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((450/100 - t) ^ 2) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hw'))
  have pC : (1 + t : ℝ) ≠ 0 := by
    have e : (1 + t : ℝ) = ((t + 1)) := by ring
    rw [e]
    exact h1
  have pC2 : (1 + t * 2 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (1 + t * 2 + t ^ 2 : ℝ) = ((t + 1) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h1
  have pC3 : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) ≠ 0 := by
    have e : (1 + t * 3 + t ^ 2 * 3 + t ^ 3 : ℝ) = ((t + 1) ^ 3) := by ring
    rw [e]
    exact pow_ne_zero 3 h1
  have pC4 : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) ≠ 0 := by
    have e : (1 + t * 4 + t ^ 2 * 6 + t ^ 3 * 4 + t ^ 4 : ℝ) = ((t + 1) ^ 4) := by ring
    rw [e]
    exact pow_ne_zero 4 h1
  have pD : (2 + t : ℝ) ≠ 0 := by
    have e : (2 + t : ℝ) = ((t + 2)) := by ring
    rw [e]
    exact h2'
  have pD2 : (4 + t * 4 + t ^ 2 : ℝ) ≠ 0 := by
    have e : (4 + t * 4 + t ^ 2 : ℝ) = ((t + 2) ^ 2) := by ring
    rw [e]
    exact pow_ne_zero 2 h2'
  convert hmain using 1
  · funext s
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    try ring
  · simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      Pi.inv_apply, Pi.neg_apply, id_eq]
    field_simp [hKne, h1, h2', hu', hw', mul_ne_zero hu' hw', pow_ne_zero 2 hu',
      pow_ne_zero 2 hw', pow_ne_zero 3 hu', pow_ne_zero 3 hw', pow_ne_zero 4 hw',
      pA, pB, pA2, pB2, pB3, pB4, pAB, pAB2, pA2B, pA3B, pA2B2, pAB3, pABsq, pB2sq, pC, pC2, pC3, pC4, pD, pD2]
    ring


/-! ## The reduced kernel on the panel, and the Taylor coefficients -/

/-- The reduced kernel: on the whole panel `tableKernel 1` is `Fl / (5 t)`. -/
private theorem tableKernel_one_eq {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    tableKernel 1 t = (log (1024 / (77674597/2500000)) * sigma0 t + 4 * log (t + 1) -
      2 * log (350/100 - t) + (450/100) * (log (350/100 - t) / (450/100 - t)) -
      log (11096371/1250000)) / (5 * t) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hu : (0 : ℝ) < 350/100 - t := by linarith [ht.2]
  have hw : (0 : ℝ) < 450/100 - t := by linarith [ht.2]
  have h1p : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have e1 : log ((t + 1) / (143/100 * (350/100 - t))) =
      log (t + 1) - log (143/100) - log (350/100 - t) := by
    rw [Real.log_div (ne_of_gt h1p) (ne_of_gt (mul_pos (by norm_num) hu)),
      Real.log_mul (by norm_num) (ne_of_gt hu)]
    ring
  have e2 : log ((t + 1) / (13/10 * (350/100 - t))) =
      log (t + 1) - log (13/10) - log (350/100 - t) := by
    rw [Real.log_div (ne_of_gt h1p) (ne_of_gt (mul_pos (by norm_num) hu)),
      Real.log_mul (by norm_num) (ne_of_gt hu)]
    ring
  have e3 : log ((t + 1) ^ 2 / (5969/1250)) = 2 * log (t + 1) - log (5969/1250) := by
    rw [Real.log_div (ne_of_gt (pow_pos h1p 2)) (by norm_num), Real.log_pow]
    norm_num
  have e4 : log (143/100) + log (13/10) + log (5969/1250) = log (11096371/1250000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := Xi2_1_1_eq ht.1 ht.2
  rw [tableKernel_1_eq, h]
  rw [show (7/2 : ℝ) = 350/100 by norm_num, show (9/2 : ℝ) = 450/100 by norm_num]
  rw [e1, e2, e3, ← e4]
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht1
  have hw' : (450/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hq0 : (1 - t / (450/100) : ℝ) ≠ 0 := by
    have hlt : t / (450/100) < 1 := by
      rw [div_lt_one (by norm_num : (0:ℝ) < 450/100)]
      linarith [ht.2]
    intro h
    linarith
  field_simp [ht0, hw', hq0]
  ring

/-- `X` coefficient of half `1`: a lower bound for `Fl` at the midpoint `89/40`. -/
private theorem ker_X_1 : (2.8323210 : ℝ) ≤
    log (1024 / (77674597/2500000)) * sigma0 (89/40) + 4 * log (89/40 + 1) -
      2 * log (350/100 - 89/40) + (450/100) * (log (350/100 - 89/40) / (450/100 - 89/40)) -
      log (11096371/1250000) := by
  have hs := sig0_lo_1
  have hc := log_c_bounds
  have hA := log_129_40_bounds
  have hM := log_51_40_bounds
  have hd := log_const_bounds
  rw [show (350/100 - 89/40 : ℝ) = (51/40) by norm_num,
      show (450/100 - 89/40 : ℝ) = (91/40) by norm_num,
      show ((89/40 : ℝ) + 1) = (129/40) by norm_num]
  have hT1 : (3.495234270 * 0.09653251 : ℝ) ≤
      log (1024 / (77674597/2500000)) * sigma0 (89/40) := by
    have s1 : (3.495234270 : ℝ) * sigma0 (89/40) ≤
        log (1024 / (77674597/2500000)) * sigma0 (89/40) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.09653251) hs)
    have s2 : (3.495234270 : ℝ) * (0.09653251 : ℝ) ≤ (3.495234270 : ℝ) * sigma0 (89/40) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.1709329502 : ℝ) ≤ 4 * log ((129/40) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.2429461787 : ℝ) ≤ -2 * log ((51/40) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.2429461786 : ℝ) / ((91/40) : ℝ) ≤ log ((51/40) : ℝ) / ((91/40) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (450/100) * (0.2429461786 / ((91/40) : ℝ)) ≤
      (450/100) * (log ((51/40) : ℝ) / ((91/40) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 450/100)
  have hT5 : -(2.183474567 : ℝ) ≤ -log (11096371/1250000) := by nlinarith [hd.2]
  have hnum : (2.8323210 : ℝ) ≤ 3.495234270 * 0.09653251 + 4 * 1.1709329502 +
      -2 * 0.2429461787 + (450/100) * (0.2429461786 / (91/40)) + -2.183474567 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of half `1`: an upper bound for `Fl'` at the midpoint `89/40`. -/
private theorem ker_B_1 :
    log (1024 / (77674597/2500000)) * (log ((89/40 + 2) / 3) / (89/40 + 1)) / (1 - sigma 3 5 4) +
        4 / (89/40 + 1) + 2 / (350/100 - 89/40) +
        (450/100) * (-1 / ((350/100 - 89/40) * (450/100 - 89/40)) +
          log (350/100 - 89/40) / (450/100 - 89/40) ^ 2) ≤ (1.917 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_169_120_bounds
  have hM := log_51_40_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show ((89/40 : ℝ) + 1) = (129/40) by norm_num,
      show (((89/40 : ℝ) + 2) / 3) = (169/120 : ℝ) by norm_num,
      show (350/100 - 89/40 : ℝ) = (51/40) by norm_num,
      show (450/100 - 89/40 : ℝ) = (91/40) by norm_num]
  have hXpos : (0 : ℝ) ≤ log (169/120 : ℝ) / ((129/40) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (77674597/2500000)) * (log (169/120 : ℝ) / ((129/40) : ℝ)) ≤
      (3.495234271 : ℝ) * (0.3424069722 / ((129/40) : ℝ)) := by
    have a1 : log (1024 / (77674597/2500000)) * (log (169/120 : ℝ) / ((129/40) : ℝ)) ≤
        (3.495234271 : ℝ) * (log (169/120 : ℝ) / ((129/40) : ℝ)) :=
      mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.495234271 : ℝ) * (log (169/120 : ℝ) / ((129/40) : ℝ)) ≤
        (3.495234271 : ℝ) * (0.3424069722 / ((129/40) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (77674597/2500000)) * (log (169/120 : ℝ) / ((129/40) : ℝ)) /
        (1 - sigma 3 5 4) ≤
        (3.495234271 : ℝ) * (0.3424069722 / ((129/40) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (77674597/2500000)) * (log (169/120 : ℝ) / ((129/40) : ℝ)) /
          (1 - sigma 3 5 4) ≤
          (3.495234271 : ℝ) * (0.3424069722 / ((129/40) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.495234271 : ℝ) * (0.3424069722 / ((129/40) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.495234271 : ℝ) * (0.3424069722 / ((129/40) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (450/100) * (-1 / (((51/40) : ℝ) * ((91/40) : ℝ)) +
        log ((51/40) : ℝ) / ((91/40) : ℝ) ^ 2) ≤
      (450/100) * (-1 / (((51/40) : ℝ) * ((91/40) : ℝ)) +
        (0.2429461787 : ℝ) / ((91/40) : ℝ) ^ 2) := by
    have s : log ((51/40) : ℝ) / ((91/40) : ℝ) ^ 2 ≤ (0.2429461787 : ℝ) / ((91/40) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 450/100)
  have hnum : (3.495234271 : ℝ) * (0.3424069722 / ((129/40) : ℝ)) / (0.828306575 : ℝ) +
      4 / ((129/40) : ℝ) + 2 / ((51/40) : ℝ) +
      (450/100) * (-1 / (((51/40) : ℝ) * ((91/40) : ℝ)) +
        (0.2429461787 : ℝ) / ((91/40) : ℝ) ^ 2) ≤
      (1.917 : ℝ) := by norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of half `1`: a lower bound for `Fl''/2` at the midpoint `89/40`. -/
private theorem ker_C_1 : (-0.69 : ℝ) ≤
    (log (1024 / (77674597/2500000)) *
          ((1 / (89/40 + 2) * (89/40 + 1) - log ((89/40 + 2) / 3)) / (89/40 + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / (89/40 + 1) ^ 2 + 2 / (350/100 - 89/40) ^ 2 +
        (450/100) * (-1 / ((350/100 - 89/40) ^ 2 * (450/100 - 89/40)) -
          2 / ((350/100 - 89/40) * (450/100 - 89/40) ^ 2) +
          2 * log (350/100 - 89/40) / (450/100 - 89/40) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_169_120_bounds
  have hM := log_51_40_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((89/40 : ℝ) + 2) / 3) = (169/120 : ℝ) by norm_num,
      show ((89/40 : ℝ) + 1) = (129/40) by norm_num,
      show ((89/40 : ℝ) + 2) = (169/40) by norm_num,
      show (350/100 - 89/40 : ℝ) = (51/40) by norm_num,
      show (450/100 - 89/40 : ℝ) = (91/40) by norm_num]
  have hT1 : (3.495234270 : ℝ) *
        ((1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2) /
        (0.828306585 : ℝ) ≤
      log (1024 / (77674597/2500000)) *
        ((1 / (169/40) * (129/40) - log (169/120 : ℝ)) / ((129/40) : ℝ) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hXlo : ((1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2) ≤
        ((1 / (169/40) * (129/40) - log (169/120 : ℝ)) / ((129/40) : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith [hL.2]
    have hXpos : (0 : ℝ) ≤
        (1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2 := by norm_num
    have hprod : (3.495234270 : ℝ) *
          ((1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2) ≤
        log (1024 / (77674597/2500000)) *
          ((1 / (169/40) * (129/40) - log (169/120 : ℝ)) / ((129/40) : ℝ) ^ 2) :=
      mul_le_mul hc.1 hXlo hXpos (by linarith [hc.1])
    have hApos : (0 : ℝ) ≤ (3.495234270 : ℝ) *
        ((1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2) := by norm_num
    have h1 : (3.495234270 : ℝ) *
          ((1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2) /
          (0.828306585 : ℝ) ≤
        (3.495234270 : ℝ) *
          ((1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2) /
          (1 - sigma 3 5 4) := by
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 0.828306585) hK]
      exact mul_le_mul_of_nonneg_left hKhi hApos
    exact le_trans h1 (div_le_div_of_nonneg_right hprod hK.le)
  have hlog3 : 2 * (0.2429461786 : ℝ) / ((91/40) : ℝ) ^ 3 ≤
      2 * log ((51/40) : ℝ) / ((91/40) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [hM.1]
  have hnum : (-0.69 : ℝ) ≤ ((3.495234270 : ℝ) *
        ((1 / (169/40) * (129/40) - (0.3424069722 : ℝ)) / ((129/40) : ℝ) ^ 2) /
        (0.828306585 : ℝ) -
        4 / ((129/40) : ℝ) ^ 2 + 2 / ((51/40) : ℝ) ^ 2 +
        (450/100) * (-1 / (((51/40) : ℝ) ^ 2 * ((91/40) : ℝ)) -
          2 / (((51/40) : ℝ) * ((91/40) : ℝ) ^ 2) +
          2 * (0.2429461786 : ℝ) / ((91/40) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hlog3, hnum]

/-- `D` coefficient of half `1`: the third derivative of `Fl` at the midpoint `89/40` is
negative and bounded below by a constant, which is all the panel bound needs. -/
private theorem ker_D_1 :
    (log (1024 / (77674597/2500000)) *
          (1 / ((89/40 + 2) ^ 2 * (89/40 + 1) ^ 2) - 3 / ((89/40 + 2) * (89/40 + 1) ^ 2) +
            2 * log ((89/40 + 2) / 3) / (89/40 + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (89/40 + 1) ^ 3 + 4 / (350/100 - 89/40) ^ 3 +
        (450/100) * (-2 / ((350/100 - 89/40) ^ 3 * (450/100 - 89/40)) -
          3 / ((350/100 - 89/40) ^ 2 * (450/100 - 89/40) ^ 2) -
          6 / ((350/100 - 89/40) * (450/100 - 89/40) ^ 3) +
          6 * log (350/100 - 89/40) / (450/100 - 89/40) ^ 4)) / 6 ≤ (-0.51 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_169_120_bounds
  have hM := log_51_40_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((89/40 : ℝ) + 2) / 3) = (169/120 : ℝ) by norm_num,
      show ((89/40 : ℝ) + 1) = (129/40) by norm_num,
      show ((89/40 : ℝ) + 2) = (169/40) by norm_num,
      show (350/100 - 89/40 : ℝ) = (51/40) by norm_num,
      show (450/100 - 89/40 : ℝ) = (91/40) by norm_num]
  have hXhi : (1 / (((169/40) : ℝ) ^ 2 * ((129/40) : ℝ) ^ 2) -
        3 / (((169/40) : ℝ) * ((129/40) : ℝ) ^ 2) +
        2 * log (169/120 : ℝ) / ((129/40) : ℝ) ^ 3) ≤ (-0.0416 : ℝ) := by
    have h1 : 1 / (((169/40) : ℝ) ^ 2 * ((129/40) : ℝ) ^ 2) ≤ (0.005387 : ℝ) := by norm_num
    have h2 : (0.068270 : ℝ) ≤ 3 / (((169/40) : ℝ) * ((129/40) : ℝ) ^ 2) := by norm_num
    have h3 : 2 * log (169/120 : ℝ) / ((129/40) : ℝ) ^ 3 ≤
        2 * (0.3424069722 : ℝ) / ((129/40) : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hL.2]
    have h4 : 2 * (0.3424069722 : ℝ) / ((129/40) : ℝ) ^ 3 ≤ (0.020418 : ℝ) := by norm_num
    linarith
  have hXneg : (1 / (((169/40) : ℝ) ^ 2 * ((129/40) : ℝ) ^ 2) -
        3 / (((169/40) : ℝ) * ((129/40) : ℝ) ^ 2) +
        2 * log (169/120 : ℝ) / ((129/40) : ℝ) ^ 3) < 0 := lt_of_le_of_lt hXhi (by norm_num)
  have hT1 : log (1024 / (77674597/2500000)) *
        (1 / (((169/40) : ℝ) ^ 2 * ((129/40) : ℝ) ^ 2) -
        3 / (((169/40) : ℝ) * ((129/40) : ℝ) ^ 2) +
        2 * log (169/120 : ℝ) / ((129/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤ (-0.1755 : ℝ) := by
    have ha : log (1024 / (77674597/2500000)) *
          (1 / (((169/40) : ℝ) ^ 2 * ((129/40) : ℝ) ^ 2) -
          3 / (((169/40) : ℝ) * ((129/40) : ℝ) ^ 2) +
          2 * log (169/120 : ℝ) / ((129/40) : ℝ) ^ 3) ≤ (3.495234270 : ℝ) * (-0.0416) :=
      mul_le_mul_of_nonpos_right hc.1 (le_of_lt hXneg) |>.trans
        (mul_le_mul_of_nonneg_left hXhi (by norm_num))
    have hx : (3.495234270 : ℝ) * (-0.0416) < 0 := by norm_num
    have h1 : log (1024 / (77674597/2500000)) *
          (1 / (((169/40) : ℝ) ^ 2 * ((129/40) : ℝ) ^ 2) -
          3 / (((169/40) : ℝ) * ((129/40) : ℝ) ^ 2) +
          2 * log (169/120 : ℝ) / ((129/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤
        (3.495234270 : ℝ) * (-0.0416) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right ha hK.le
    have h2 : (3.495234270 : ℝ) * (-0.0416) / (1 - sigma 3 5 4) ≤
        (3.495234270 : ℝ) * (-0.0416) / (0.828306585 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num : (0:ℝ) < 0.828306585)]
      nlinarith [hKhi, hx]
    have h3 : (3.495234270 : ℝ) * (-0.0416) / (0.828306585 : ℝ) ≤ (-0.1755 : ℝ) := by norm_num
    linarith [h1, h2, h3]
  have hT2 : 8 / (((129/40) : ℝ) ^ 3) ≤ (0.2386 : ℝ) := by norm_num
  have hT3 : 4 / (((51/40) : ℝ) ^ 3) ≤ (1.9303 : ℝ) := by norm_num
  have hT4 : (450/100) * (-2 / (((51/40) : ℝ) ^ 3 * ((91/40) : ℝ)) -
        3 / (((51/40) : ℝ) ^ 2 * ((91/40) : ℝ) ^ 2) -
        6 / (((51/40) : ℝ) * ((91/40) : ℝ) ^ 3) +
        6 * log ((51/40) : ℝ) / ((91/40) : ℝ) ^ 4) ≤ (-5.0660 : ℝ) := by
    have h5a : (0.4241 : ℝ) ≤ 2 / (((51/40) : ℝ) ^ 3 * ((91/40) : ℝ)) := by norm_num
    have h5b : (0.3565 : ℝ) ≤ 3 / (((51/40) : ℝ) ^ 2 * ((91/40) : ℝ) ^ 2) := by norm_num
    have h5c : (0.3996 : ℝ) ≤ 6 / (((51/40) : ℝ) * ((91/40) : ℝ) ^ 3) := by norm_num
    have h5d : 6 * log ((51/40) : ℝ) / ((91/40) : ℝ) ^ 4 ≤
        6 * (0.2429461787 : ℝ) / ((91/40) : ℝ) ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hM.2]
    have h5e : 6 * (0.2429461787 : ℝ) / ((91/40) : ℝ) ^ 4 ≤ (0.054424 : ℝ) := by norm_num
    linarith [h5a, h5b, h5c, h5d, h5e]
  have hnum : (-0.1755 : ℝ) + 0.2386 + 1.9303 + (-5.0660) ≤ 6 * (-0.51) := by norm_num
  linarith [hT1, hT2, hT3, hT4, hnum]

/-- `X` coefficient of half `2`: a lower bound for `Fl` at the midpoint `91/40`. -/
private theorem ker_X_2 : (2.926371 : ℝ) ≤
    log (1024 / (77674597/2500000)) * sigma0 (91/40) + 4 * log (91/40 + 1) -
      2 * log (350/100 - 91/40) + (450/100) * (log (350/100 - 91/40) / (450/100 - 91/40)) -
      log (11096371/1250000) := by
  have hs := sig0_lo_2
  have hc := log_c_bounds
  have hA := log_131_40_bounds
  have hM := log_49_40_bounds
  have hd := log_const_bounds
  rw [show (350/100 - 91/40 : ℝ) = (49/40) by norm_num,
      show (450/100 - 91/40 : ℝ) = (89/40) by norm_num,
      show ((91/40 : ℝ) + 1) = (131/40) by norm_num]
  have hT1 : (3.495234270 * 0.10300155 : ℝ) ≤
      log (1024 / (77674597/2500000)) * sigma0 (91/40) := by
    have s1 : (3.495234270 : ℝ) * sigma0 (91/40) ≤
        log (1024 / (77674597/2500000)) * sigma0 (91/40) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.10300155) hs)
    have s2 : (3.495234270 : ℝ) * (0.10300155 : ℝ) ≤ (3.495234270 : ℝ) * sigma0 (91/40) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.1863178690 : ℝ) ≤ 4 * log ((131/40) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.2029408440 : ℝ) ≤ -2 * log ((49/40) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.2029408439 : ℝ) / ((89/40) : ℝ) ≤ log ((49/40) : ℝ) / ((89/40) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (450/100) * (0.2029408439 / ((89/40) : ℝ)) ≤
      (450/100) * (log ((49/40) : ℝ) / ((89/40) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 450/100)
  have hT5 : -(2.183474567 : ℝ) ≤ -log (11096371/1250000) := by nlinarith [hd.2]
  have hnum : (2.926371 : ℝ) ≤ 3.495234270 * 0.10300155 + 4 * 1.1863178690 +
      -2 * 0.2029408440 + (450/100) * (0.2029408439 / (89/40)) + -2.183474567 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of half `2`: an upper bound for `Fl'` at the midpoint `91/40`. -/
private theorem ker_B_2 :
    log (1024 / (77674597/2500000)) * (log ((91/40 + 2) / 3) / (91/40 + 1)) / (1 - sigma 3 5 4) +
        4 / (91/40 + 1) + 2 / (350/100 - 91/40) +
        (450/100) * (-1 / ((350/100 - 91/40) * (450/100 - 91/40)) +
          log (350/100 - 91/40) / (450/100 - 91/40) ^ 2) ≤ (1.845 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_57_40_bounds
  have hM := log_49_40_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show ((91/40 : ℝ) + 1) = (131/40) by norm_num,
      show (((91/40 : ℝ) + 2) / 3) = (57/40 : ℝ) by norm_num,
      show (350/100 - 91/40 : ℝ) = (49/40) by norm_num,
      show (450/100 - 91/40 : ℝ) = (89/40) by norm_num]
  have hXpos : (0 : ℝ) ≤ log (57/40 : ℝ) / ((131/40) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (77674597/2500000)) * (log (57/40 : ℝ) / ((131/40) : ℝ)) ≤
      (3.495234271 : ℝ) * (0.3541718138 / ((131/40) : ℝ)) := by
    have a1 : log (1024 / (77674597/2500000)) * (log (57/40 : ℝ) / ((131/40) : ℝ)) ≤
        (3.495234271 : ℝ) * (log (57/40 : ℝ) / ((131/40) : ℝ)) :=
      mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.495234271 : ℝ) * (log (57/40 : ℝ) / ((131/40) : ℝ)) ≤
        (3.495234271 : ℝ) * (0.3541718138 / ((131/40) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (77674597/2500000)) * (log (57/40 : ℝ) / ((131/40) : ℝ)) /
        (1 - sigma 3 5 4) ≤
        (3.495234271 : ℝ) * (0.3541718138 / ((131/40) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (77674597/2500000)) * (log (57/40 : ℝ) / ((131/40) : ℝ)) /
          (1 - sigma 3 5 4) ≤
          (3.495234271 : ℝ) * (0.3541718138 / ((131/40) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.495234271 : ℝ) * (0.3541718138 / ((131/40) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.495234271 : ℝ) * (0.3541718138 / ((131/40) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (450/100) * (-1 / (((49/40) : ℝ) * ((89/40) : ℝ)) +
        log ((49/40) : ℝ) / ((89/40) : ℝ) ^ 2) ≤
      (450/100) * (-1 / (((49/40) : ℝ) * ((89/40) : ℝ)) +
        (0.2029408440 : ℝ) / ((89/40) : ℝ) ^ 2) := by
    have s : log ((49/40) : ℝ) / ((89/40) : ℝ) ^ 2 ≤ (0.2029408440 : ℝ) / ((89/40) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 450/100)
  have hnum : (3.495234271 : ℝ) * (0.3541718138 / ((131/40) : ℝ)) / (0.828306575 : ℝ) +
      4 / ((131/40) : ℝ) + 2 / ((49/40) : ℝ) +
      (450/100) * (-1 / (((49/40) : ℝ) * ((89/40) : ℝ)) +
        (0.2029408440 : ℝ) / ((89/40) : ℝ) ^ 2) ≤
      (1.845 : ℝ) := by norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of half `2`: a lower bound for `Fl''/2` at the midpoint `91/40`. -/
private theorem ker_C_2 : (-0.7722 : ℝ) ≤
    (log (1024 / (77674597/2500000)) *
          ((1 / (91/40 + 2) * (91/40 + 1) - log ((91/40 + 2) / 3)) / (91/40 + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / (91/40 + 1) ^ 2 + 2 / (350/100 - 91/40) ^ 2 +
        (450/100) * (-1 / ((350/100 - 91/40) ^ 2 * (450/100 - 91/40)) -
          2 / ((350/100 - 91/40) * (450/100 - 91/40) ^ 2) +
          2 * log (350/100 - 91/40) / (450/100 - 91/40) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_57_40_bounds
  have hM := log_49_40_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((91/40 : ℝ) + 2) / 3) = (57/40 : ℝ) by norm_num,
      show ((91/40 : ℝ) + 1) = (131/40) by norm_num,
      show ((91/40 : ℝ) + 2) = (171/40) by norm_num,
      show (350/100 - 91/40 : ℝ) = (49/40) by norm_num,
      show (450/100 - 91/40 : ℝ) = (89/40) by norm_num]
  have hT1 : (3.495234270 : ℝ) *
        ((1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2) /
        (0.828306585 : ℝ) ≤
      log (1024 / (77674597/2500000)) *
        ((1 / (171/40) * (131/40) - log (57/40 : ℝ)) / ((131/40) : ℝ) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hXlo : ((1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2) ≤
        ((1 / (171/40) * (131/40) - log (57/40 : ℝ)) / ((131/40) : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith [hL.2]
    have hXpos : (0 : ℝ) ≤
        (1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2 := by norm_num
    have hprod : (3.495234270 : ℝ) *
          ((1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2) ≤
        log (1024 / (77674597/2500000)) *
          ((1 / (171/40) * (131/40) - log (57/40 : ℝ)) / ((131/40) : ℝ) ^ 2) :=
      mul_le_mul hc.1 hXlo hXpos (by linarith [hc.1])
    have hApos : (0 : ℝ) ≤ (3.495234270 : ℝ) *
        ((1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2) := by norm_num
    have h1 : (3.495234270 : ℝ) *
          ((1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2) /
          (0.828306585 : ℝ) ≤
        (3.495234270 : ℝ) *
          ((1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2) /
          (1 - sigma 3 5 4) := by
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 0.828306585) hK]
      exact mul_le_mul_of_nonneg_left hKhi hApos
    exact le_trans h1 (div_le_div_of_nonneg_right hprod hK.le)
  have hlog3 : 2 * (0.2029408439 : ℝ) / ((89/40) : ℝ) ^ 3 ≤
      2 * log ((49/40) : ℝ) / ((89/40) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [hM.1]
  have hnum : (-0.7722 : ℝ) ≤ ((3.495234270 : ℝ) *
        ((1 / (171/40) * (131/40) - (0.3541718138 : ℝ)) / ((131/40) : ℝ) ^ 2) /
        (0.828306585 : ℝ) -
        4 / ((131/40) : ℝ) ^ 2 + 2 / ((49/40) : ℝ) ^ 2 +
        (450/100) * (-1 / (((49/40) : ℝ) ^ 2 * ((89/40) : ℝ)) -
          2 / (((49/40) : ℝ) * ((89/40) : ℝ) ^ 2) +
          2 * (0.2029408439 : ℝ) / ((89/40) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hlog3, hnum]

/-- `D` coefficient of half `2`: an upper bound for `Fl'''/6` at the midpoint `91/40`. -/
private theorem ker_D_2 :
    (log (1024 / (77674597/2500000)) *
          (1 / ((91/40 + 2) ^ 2 * (91/40 + 1) ^ 2) - 3 / ((91/40 + 2) * (91/40 + 1) ^ 2) +
            2 * log ((91/40 + 2) / 3) / (91/40 + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (91/40 + 1) ^ 3 + 4 / (350/100 - 91/40) ^ 3 +
        (450/100) * (-2 / ((350/100 - 91/40) ^ 3 * (450/100 - 91/40)) -
          3 / ((350/100 - 91/40) ^ 2 * (450/100 - 91/40) ^ 2) -
          6 / ((350/100 - 91/40) * (450/100 - 91/40) ^ 3) +
          6 * log (350/100 - 91/40) / (450/100 - 91/40) ^ 4)) / 6 ≤ (-0.59 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_57_40_bounds
  have hM := log_49_40_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((91/40 : ℝ) + 2) / 3) = (57/40 : ℝ) by norm_num,
      show ((91/40 : ℝ) + 1) = (131/40) by norm_num,
      show ((91/40 : ℝ) + 2) = (171/40) by norm_num,
      show (350/100 - 91/40 : ℝ) = (49/40) by norm_num,
      show (450/100 - 91/40 : ℝ) = (89/40) by norm_num]
  have hXhi : (1 / (((171/40) : ℝ) ^ 2 * ((131/40) : ℝ) ^ 2) -
        3 / (((171/40) : ℝ) * ((131/40) : ℝ) ^ 2) +
        2 * log (57/40 : ℝ) / ((131/40) : ℝ) ^ 3) ≤ (-0.0401 : ℝ) := by
    have h1 : 1 / (((171/40) : ℝ) ^ 2 * ((131/40) : ℝ) ^ 2) ≤ (0.005102 : ℝ) := by norm_num
    have h2 : (0.065427 : ℝ) ≤ 3 / (((171/40) : ℝ) * ((131/40) : ℝ) ^ 2) := by norm_num
    have h3 : 2 * log (57/40 : ℝ) / ((131/40) : ℝ) ^ 3 ≤
        2 * (0.3541718138 : ℝ) / ((131/40) : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hL.2]
    have h4 : 2 * (0.3541718138 : ℝ) / ((131/40) : ℝ) ^ 3 ≤ (0.020166 : ℝ) := by norm_num
    linarith
  have hXneg : (1 / (((171/40) : ℝ) ^ 2 * ((131/40) : ℝ) ^ 2) -
        3 / (((171/40) : ℝ) * ((131/40) : ℝ) ^ 2) +
        2 * log (57/40 : ℝ) / ((131/40) : ℝ) ^ 3) < 0 := lt_of_le_of_lt hXhi (by norm_num)
  have hT1 : log (1024 / (77674597/2500000)) *
        (1 / (((171/40) : ℝ) ^ 2 * ((131/40) : ℝ) ^ 2) -
        3 / (((171/40) : ℝ) * ((131/40) : ℝ) ^ 2) +
        2 * log (57/40 : ℝ) / ((131/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤ (-0.1692 : ℝ) := by
    have ha : log (1024 / (77674597/2500000)) *
          (1 / (((171/40) : ℝ) ^ 2 * ((131/40) : ℝ) ^ 2) -
          3 / (((171/40) : ℝ) * ((131/40) : ℝ) ^ 2) +
          2 * log (57/40 : ℝ) / ((131/40) : ℝ) ^ 3) ≤ (3.495234270 : ℝ) * (-0.0401) :=
      mul_le_mul_of_nonpos_right hc.1 (le_of_lt hXneg) |>.trans
        (mul_le_mul_of_nonneg_left hXhi (by norm_num))
    have hx : (3.495234270 : ℝ) * (-0.0401) < 0 := by norm_num
    have h1 : log (1024 / (77674597/2500000)) *
          (1 / (((171/40) : ℝ) ^ 2 * ((131/40) : ℝ) ^ 2) -
          3 / (((171/40) : ℝ) * ((131/40) : ℝ) ^ 2) +
          2 * log (57/40 : ℝ) / ((131/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤
        (3.495234270 : ℝ) * (-0.0401) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right ha hK.le
    have h2 : (3.495234270 : ℝ) * (-0.0401) / (1 - sigma 3 5 4) ≤
        (3.495234270 : ℝ) * (-0.0401) / (0.828306585 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num : (0:ℝ) < 0.828306585)]
      nlinarith [hKhi, hx]
    have h3 : (3.495234270 : ℝ) * (-0.0401) / (0.828306585 : ℝ) ≤ (-0.1692 : ℝ) := by norm_num
    linarith [h1, h2, h3]
  have hT2 : 8 / (((131/40) : ℝ) ^ 3) ≤ (0.2278 : ℝ) := by norm_num
  have hT3 : 4 / (((49/40) : ℝ) ^ 3) ≤ (2.1760 : ℝ) := by norm_num
  have hT4 : (450/100) * (-2 / (((49/40) : ℝ) ^ 3 * ((89/40) : ℝ)) -
        3 / (((49/40) : ℝ) ^ 2 * ((89/40) : ℝ) ^ 2) -
        6 / (((49/40) : ℝ) * ((89/40) : ℝ) ^ 3) +
        6 * log ((49/40) : ℝ) / ((89/40) : ℝ) ^ 4) ≤ (-5.7938 : ℝ) := by
    have h5a : (0.4889 : ℝ) ≤ 2 / (((49/40) : ℝ) ^ 3 * ((89/40) : ℝ)) := by norm_num
    have h5b : (0.4037 : ℝ) ≤ 3 / (((49/40) : ℝ) ^ 2 * ((89/40) : ℝ) ^ 2) := by norm_num
    have h5c : (0.4446 : ℝ) ≤ 6 / (((49/40) : ℝ) * ((89/40) : ℝ) ^ 3) := by norm_num
    have h5d : 6 * log ((49/40) : ℝ) / ((89/40) : ℝ) ^ 4 ≤
        6 * (0.2029408440 : ℝ) / ((89/40) : ℝ) ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hM.2]
    have h5e : 6 * (0.2029408440 : ℝ) / ((89/40) : ℝ) ^ 4 ≤ (0.049683 : ℝ) := by norm_num
    linarith [h5a, h5b, h5c, h5d, h5e]
  have hnum : (-0.1692 : ℝ) + 0.2278 + 2.1760 + (-5.7938) ≤ 6 * (-0.59) := by norm_num
  linarith [hT1, hT2, hT3, hT4, hnum]

/-! ## Enclosure of the fourth derivative on the panel -/

private theorem F4a {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (-0.00264 : ℝ) ≤ -2 / ((t + 2) ^ 3 * (t + 1) ^ 2) := by
  have hp1 : (21/5 : ℝ) ≤ t + 2 := by linarith [ht.1]
  have hp2 : (16/5 : ℝ) ≤ t + 1 := by linarith [ht.1]
  have pA : (0 : ℝ) < (t + 2) ^ 3 := by positivity
  have q : (0 : ℝ) < (t + 2) ^ 3 * (t + 1) ^ 2 := by positivity
  have e1 : (21/5 : ℝ) ^ 3 ≤ (t + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hp1 3
  have e3 : (16/5 : ℝ) ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2 2
  have hD1 : (21/5 : ℝ) ^ 3 * (16/5) ^ 2 ≤ (t + 2) ^ 3 * (t + 1) ^ 2 :=
    mul_le_mul e1 e3 (by norm_num) (le_of_lt pA)
  have key : 2 / ((t + 2) ^ 3 * (t + 1) ^ 2) ≤ (0.00264 : ℝ) := by
    rw [div_le_iff₀ q]
    have hh : (0.00264 : ℝ) * ((21/5 : ℝ) ^ 3 * (16/5) ^ 2) ≤
        0.00264 * ((t + 2) ^ 3 * (t + 1) ^ 2) := mul_le_mul_of_nonneg_left hD1 (by norm_num)
    have hm : (2 : ℝ) ≤ 0.00264 * ((21/5 : ℝ) ^ 3 * (16/5) ^ 2) := by norm_num
    linarith [hm, hh]
  rw [neg_div]
  exact neg_le_neg key

private theorem F4b {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (-0.00347 : ℝ) ≤ -(2 / ((t + 2) ^ 2 * (t + 1) ^ 3)) := by
  have hp1 : (21/5 : ℝ) ≤ t + 2 := by linarith [ht.1]
  have hp2 : (16/5 : ℝ) ≤ t + 1 := by linarith [ht.1]
  have pA : (0 : ℝ) < (t + 2) ^ 2 := by positivity
  have q : (0 : ℝ) < (t + 2) ^ 2 * (t + 1) ^ 3 := by positivity
  have e2 : (21/5 : ℝ) ^ 2 ≤ (t + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hp1 2
  have e4 : (16/5 : ℝ) ^ 3 ≤ (t + 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
  have hD2 : (21/5 : ℝ) ^ 2 * (16/5) ^ 3 ≤ (t + 2) ^ 2 * (t + 1) ^ 3 :=
    mul_le_mul e2 e4 (by norm_num) (le_of_lt pA)
  have key : 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) ≤ (0.00347 : ℝ) := by
    rw [div_le_iff₀ q]
    have hh : (0.00347 : ℝ) * ((21/5 : ℝ) ^ 2 * (16/5) ^ 3) ≤
        0.00347 * ((t + 2) ^ 2 * (t + 1) ^ 3) := mul_le_mul_of_nonneg_left hD2 (by norm_num)
    have hm : (2 : ℝ) ≤ 0.00347 * ((21/5 : ℝ) ^ 2 * (16/5) ^ 3) := by norm_num
    linarith [hm, hh]
  exact neg_le_neg key

private theorem F4c {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (0.0148 : ℝ) ≤ 3 / ((t + 2) ^ 2 * (t + 1) ^ 2) := by
  have h1 : (0 : ℝ) < t + 2 := by linarith [ht.1]
  have h2 : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have pC : (0 : ℝ) < (t + 1) ^ 2 := by positivity
  have q : (0 : ℝ) < (t + 2) ^ 2 * (t + 1) ^ 2 := by positivity
  have g1 : (t + 2) ^ 2 ≤ (43/10 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
  have g2 : (t + 1) ^ 2 ≤ (33/10 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
  have hD3 : (t + 2) ^ 2 * (t + 1) ^ 2 ≤ (43/10 : ℝ) ^ 2 * (33/10) ^ 2 :=
    mul_le_mul g1 g2 (le_of_lt pC) (by norm_num)
  rw [le_div_iff₀ q]
  have hh : (0.0148 : ℝ) * ((t + 2) ^ 2 * (t + 1) ^ 2) ≤
      0.0148 * ((43/10 : ℝ) ^ 2 * (33/10) ^ 2) := mul_le_mul_of_nonneg_left hD3 (by norm_num)
  have hm : (0.0148 : ℝ) * ((43/10 : ℝ) ^ 2 * (33/10) ^ 2) ≤ 3 := by norm_num
  linarith [hm, hh]

private theorem F4d {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (0.0517 : ℝ) ≤ 8 / ((t + 2) * (t + 1) ^ 3) := by
  have h1 : (0 : ℝ) < t + 2 := by linarith [ht.1]
  have h2 : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have pD : (0 : ℝ) < (t + 1) ^ 3 := by positivity
  have q : (0 : ℝ) < (t + 2) * (t + 1) ^ 3 := by positivity
  have g3 : t + 2 ≤ (43/10 : ℝ) := by linarith [ht.2]
  have g4 : (t + 1) ^ 3 ≤ (33/10 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 3
  have hD4 : (t + 2) * (t + 1) ^ 3 ≤ (43/10 : ℝ) * (33/10) ^ 3 :=
    mul_le_mul g3 g4 (le_of_lt pD) (by norm_num)
  rw [le_div_iff₀ q]
  have hh : (0.0517 : ℝ) * ((t + 2) * (t + 1) ^ 3) ≤ (0.0517 : ℝ) * ((43/10 : ℝ) * (33/10) ^ 3) :=
    mul_le_mul_of_nonneg_left hD4 (by norm_num)
  have hm : (0.0517 : ℝ) * ((43/10 : ℝ) * (33/10) ^ 3) ≤ 8 := by norm_num
  linarith [hm, hh]

private theorem F4e {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    6 * log ((t + 2) / 3) / (t + 1) ^ 4 ≤ (0.0249 : ℝ) := by
  have h2 : (1 : ℝ) < t + 2 := by linarith [ht.1]
  have hp2 : (16/5 : ℝ) ≤ t + 1 := by linarith [ht.1]
  have q5 : (0 : ℝ) < (t + 1) ^ 4 := by positivity
  have hle2 : log ((t + 2) / 3) ≤ (t + 2) / 3 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith [h2] : (0 : ℝ) < (t + 2) / 3)
  have hm : 6 * log ((t + 2) / 3) ≤ (13/5 : ℝ) := by linarith [hle2, ht.2]
  have h4 : (16/5 : ℝ) ^ 4 ≤ (t + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hp2 4
  rw [div_le_iff₀ q5]
  have hx : (13/5 : ℝ) ≤ 0.0249 * (t + 1) ^ 4 := by nlinarith [h4]
  linarith [hm, hx]

private theorem F4T {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    24 / (t + 1) ^ 4 ≤ (0.229 : ℝ) := by
  have hp2 : (16/5 : ℝ) ≤ t + 1 := by linarith [ht.1]
  have q5 : (0 : ℝ) < (t + 1) ^ 4 := by positivity
  have h4 : (16/5 : ℝ) ^ 4 ≤ (t + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hp2 4
  rw [div_le_iff₀ q5]
  nlinarith [h4]

private theorem F4F1 {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (-1.32 : ℝ) ≤ -6 / ((350/100 - t) ^ 4 * (450/100 - t)) := by
  have hup : (0 : ℝ) < 350/100 - t := by linarith [ht.2]
  have hw : (0 : ℝ) < 450/100 - t := by linarith [ht.2]
  have hu57 : (6/5 : ℝ) ≤ 350/100 - t := by linarith [ht.2]
  have hw107 : (11/5 : ℝ) ≤ 450/100 - t := by linarith [ht.2]
  have pA : (0 : ℝ) < (350/100 - t) ^ 4 := by positivity
  have p5 : (0 : ℝ) < (350/100 - t) ^ 4 * (450/100 - t) := by positivity
  have k1 : (6/5 : ℝ) ^ 4 ≤ (350/100 - t) ^ 4 := pow_le_pow_left₀ (by norm_num) hu57 4
  have hb1 : (6/5 : ℝ) ^ 4 * (11/5) ≤ (350/100 - t) ^ 4 * (450/100 - t) :=
    mul_le_mul k1 hw107 (by norm_num) (le_of_lt pA)
  have key : 6 / ((350/100 - t) ^ 4 * (450/100 - t)) ≤ (1.32 : ℝ) := by
    rw [div_le_iff₀ p5]
    have hh : (1.32 : ℝ) * ((6/5 : ℝ) ^ 4 * (11/5)) ≤
        1.32 * ((350/100 - t) ^ 4 * (450/100 - t)) := mul_le_mul_of_nonneg_left hb1 (by norm_num)
    have hm : (6 : ℝ) ≤ 1.32 * ((6/5 : ℝ) ^ 4 * (11/5)) := by norm_num
    linarith [hm, hh]
  rw [neg_div]
  exact neg_le_neg key

private theorem F4F2 {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (-0.957 : ℝ) ≤ -(8 / ((350/100 - t) ^ 3 * (450/100 - t) ^ 2)) := by
  have hup : (0 : ℝ) < 350/100 - t := by linarith [ht.2]
  have hw : (0 : ℝ) < 450/100 - t := by linarith [ht.2]
  have hu57 : (6/5 : ℝ) ≤ 350/100 - t := by linarith [ht.2]
  have hw107 : (11/5 : ℝ) ≤ 450/100 - t := by linarith [ht.2]
  have pA : (0 : ℝ) < (350/100 - t) ^ 3 := by positivity
  have p6 : (0 : ℝ) < (350/100 - t) ^ 3 * (450/100 - t) ^ 2 := by positivity
  have k2 : (6/5 : ℝ) ^ 3 ≤ (350/100 - t) ^ 3 := pow_le_pow_left₀ (by norm_num) hu57 3
  have k3 : (11/5 : ℝ) ^ 2 ≤ (450/100 - t) ^ 2 := pow_le_pow_left₀ (by norm_num) hw107 2
  have hb2 : (6/5 : ℝ) ^ 3 * (11/5) ^ 2 ≤ (350/100 - t) ^ 3 * (450/100 - t) ^ 2 :=
    mul_le_mul k2 k3 (by norm_num) (le_of_lt pA)
  have key : 8 / ((350/100 - t) ^ 3 * (450/100 - t) ^ 2) ≤ (0.957 : ℝ) := by
    rw [div_le_iff₀ p6]
    have hh : (0.957 : ℝ) * ((6/5 : ℝ) ^ 3 * (11/5) ^ 2) ≤
        0.957 * ((350/100 - t) ^ 3 * (450/100 - t) ^ 2) := mul_le_mul_of_nonneg_left hb2 (by norm_num)
    have hm : (8 : ℝ) ≤ 0.957 * ((6/5 : ℝ) ^ 3 * (11/5) ^ 2) := by norm_num
    linarith [hm, hh]
  exact neg_le_neg key

private theorem F4F3 {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (-0.783 : ℝ) ≤ -(12 / ((350/100 - t) ^ 2 * (450/100 - t) ^ 3)) := by
  have hup : (0 : ℝ) < 350/100 - t := by linarith [ht.2]
  have hw : (0 : ℝ) < 450/100 - t := by linarith [ht.2]
  have hu57 : (6/5 : ℝ) ≤ 350/100 - t := by linarith [ht.2]
  have hw107 : (11/5 : ℝ) ≤ 450/100 - t := by linarith [ht.2]
  have pA : (0 : ℝ) < (350/100 - t) ^ 2 := by positivity
  have p7 : (0 : ℝ) < (350/100 - t) ^ 2 * (450/100 - t) ^ 3 := by positivity
  have k4 : (6/5 : ℝ) ^ 2 ≤ (350/100 - t) ^ 2 := pow_le_pow_left₀ (by norm_num) hu57 2
  have k5 : (11/5 : ℝ) ^ 3 ≤ (450/100 - t) ^ 3 := pow_le_pow_left₀ (by norm_num) hw107 3
  have hb3 : (6/5 : ℝ) ^ 2 * (11/5) ^ 3 ≤ (350/100 - t) ^ 2 * (450/100 - t) ^ 3 :=
    mul_le_mul k4 k5 (by norm_num) (le_of_lt pA)
  have key : 12 / ((350/100 - t) ^ 2 * (450/100 - t) ^ 3) ≤ (0.783 : ℝ) := by
    rw [div_le_iff₀ p7]
    have hh : (0.783 : ℝ) * ((6/5 : ℝ) ^ 2 * (11/5) ^ 3) ≤
        0.783 * ((350/100 - t) ^ 2 * (450/100 - t) ^ 3) := mul_le_mul_of_nonneg_left hb3 (by norm_num)
    have hm : (12 : ℝ) ≤ 0.783 * ((6/5 : ℝ) ^ 2 * (11/5) ^ 3) := by norm_num
    linarith [hm, hh]
  exact neg_le_neg key

private theorem F4F4 {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) :
    (-0.854 : ℝ) ≤ -(24 / ((350/100 - t) * (450/100 - t) ^ 4)) := by
  have hup : (0 : ℝ) < 350/100 - t := by linarith [ht.2]
  have hw : (0 : ℝ) < 450/100 - t := by linarith [ht.2]
  have hu57 : (6/5 : ℝ) ≤ 350/100 - t := by linarith [ht.2]
  have hw107 : (11/5 : ℝ) ≤ 450/100 - t := by linarith [ht.2]
  have p8 : (0 : ℝ) < (350/100 - t) * (450/100 - t) ^ 4 := by positivity
  have k6 : (11/5 : ℝ) ^ 4 ≤ (450/100 - t) ^ 4 := pow_le_pow_left₀ (by norm_num) hw107 4
  have hb4 : (6/5 : ℝ) * (11/5) ^ 4 ≤ (350/100 - t) * (450/100 - t) ^ 4 :=
    mul_le_mul hu57 k6 (by norm_num) (le_of_lt hup)
  have key : 24 / ((350/100 - t) * (450/100 - t) ^ 4) ≤ (0.854 : ℝ) := by
    rw [div_le_iff₀ p8]
    have hh : (0.854 : ℝ) * ((6/5 : ℝ) * (11/5) ^ 4) ≤
        0.854 * ((350/100 - t) * (450/100 - t) ^ 4) := mul_le_mul_of_nonneg_left hb4 (by norm_num)
    have hm : (24 : ℝ) ≤ 0.854 * ((6/5 : ℝ) * (11/5) ^ 4) := by norm_num
    linarith [hm, hh]
  exact neg_le_neg key

set_option maxHeartbeats 2000000 in
private theorem ker_F4_lower {t : ℝ} (ht : t ∈ Icc (11/5) (23/10)) : (-19 : ℝ) ≤
    log (1024 / (77674597/2500000)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
      24 / (t + 1) ^ 4 + 12 / (350/100 - t) ^ 4 +
      (450/100) * (-6 / ((350/100 - t) ^ 4 * (450/100 - t)) -
        8 / ((350/100 - t) ^ 3 * (450/100 - t) ^ 2) -
        12 / ((350/100 - t) ^ 2 * (450/100 - t) ^ 3) -
        24 / ((350/100 - t) * (450/100 - t) ^ 4) +
        24 * log (350/100 - t) / (450/100 - t) ^ 5) := by
  have ht1p : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have hu : (1 : ℝ) < 350/100 - t := by linarith [ht.2]
  have hwp : (0 : ℝ) < 450/100 - t := by linarith [ht.2]
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hc := log_c_bounds
  have hb1 := F4a ht
  have hb2 := F4b ht
  have hb3 := F4c ht
  have hb4 := F4d ht
  have hb5 := F4e ht
  have hbrk : (0 : ℝ) ≤ -2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
      3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
      6 * log ((t + 2) / 3) / (t + 1) ^ 4 := by linarith [hb1, hb2, hb3, hb4, hb5]
  have hS : (0 : ℝ) ≤ log (1024 / (77674597/2500000)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) :=
    div_nonneg (mul_nonneg (by linarith [hc.1]) hbrk) hK.le
  have ht1 := F4T ht
  have ht2 : (0 : ℝ) ≤ 12 / (350/100 - t) ^ 4 := by positivity
  have hf1 := F4F1 ht
  have hf2 := F4F2 ht
  have hf3 := F4F3 ht
  have hf4 := F4F4 ht
  have hue : (0 : ℝ) ≤ log (350/100 - t) := Real.log_nonneg (le_of_lt hu)
  have hf5 : (0 : ℝ) ≤ 24 * log (350/100 - t) / (450/100 - t) ^ 5 :=
    div_nonneg (by linarith [hue]) (by positivity)
  have hE : (-3.93 : ℝ) ≤ -6 / ((350/100 - t) ^ 4 * (450/100 - t)) -
      8 / ((350/100 - t) ^ 3 * (450/100 - t) ^ 2) -
      12 / ((350/100 - t) ^ 2 * (450/100 - t) ^ 3) -
      24 / ((350/100 - t) * (450/100 - t) ^ 4) +
      24 * log (350/100 - t) / (450/100 - t) ^ 5 := by linarith [hf1, hf2, hf3, hf4, hf5]
  linarith [hS, ht1, ht2, hE]

/-! ## The two half panel bounds -/

set_option maxHeartbeats 2000000 in
private theorem panel_left :
    (2545717663/200000000000 : ℝ) ≤ ∫ t in (11/5 : ℝ)..(9/4 : ℝ), tableKernel 1 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (77674597/2500000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (350/100 - s) + (450/100) * (log (350/100 - s) / (450/100 - s)) -
        log (11096371/1250000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) * (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) +
        4 / (s + 1) + 2 / (350/100 - s) +
        (450/100) * (-1 / ((350/100 - s) * (450/100 - s)) +
          log (350/100 - s) / (450/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (350/100 - s) ^ 2 +
        (450/100) * (-1 / ((350/100 - s) ^ 2 * (450/100 - s)) -
          2 / ((350/100 - s) * (450/100 - s) ^ 2) +
          2 * log (350/100 - s) / (450/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (350/100 - s) ^ 3 +
        (450/100) * (-2 / ((350/100 - s) ^ 3 * (450/100 - s)) -
          3 / ((350/100 - s) ^ 2 * (450/100 - s) ^ 2) -
          6 / ((350/100 - s) * (450/100 - s) ^ 3) +
          6 * log (350/100 - s) / (450/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) *
          (-2 / ((s + 2) ^ 3 * (s + 1) ^ 2) - 2 / ((s + 2) ^ 2 * (s + 1) ^ 3) +
            3 / ((s + 2) ^ 2 * (s + 1) ^ 2) + 8 / ((s + 2) * (s + 1) ^ 3) -
            6 * log ((s + 2) / 3) / (s + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (s + 1) ^ 4 + 12 / (350/100 - s) ^ 4 +
        (450/100) * (-6 / ((350/100 - s) ^ 4 * (450/100 - s)) -
          8 / ((350/100 - s) ^ 3 * (450/100 - s) ^ 2) -
          12 / ((350/100 - s) ^ 2 * (450/100 - s) ^ 3) -
          24 / ((350/100 - s) * (450/100 - s) ^ 4) +
          24 * log (350/100 - s) / (450/100 - s) ^ 5) with hK4
  have htay := taylor_cubic_lower (F := Fl) (F1 := K1) (F2 := K2) (F3 := K3) (F4 := K4)
    (a := (11/5 : ℝ)) (b := (9/4 : ℝ)) (m := (89/40 : ℝ)) (L := (-19 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by
      simpa only [hFl, hK1] using ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK1, hK2] using ker_hasDerivAt2 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK2, hK3] using ker_hasDerivAt3 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK3, hK4] using ker_hasDerivAt4 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK4] using ker_F4_lower (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set X : ℝ := Fl (89/40) with hX
  set Y : ℝ := K1 (89/40) with hY
  set Z : ℝ := K2 (89/40) / 2 with hZ
  set W : ℝ := K3 (89/40) / 6 with hW1
  set V : ℝ := (-19 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (11/5 : ℝ) (9/4),
      X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 + W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW1, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 +
      W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4) / (5 * t)) volume (11/5) (9/4) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (11/5:ℝ) ≤ 9/4)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (11/5 : ℝ) (9/4 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (11/5) (9/4) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (11/5:ℝ) ≤ 9/4)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (11/5 : ℝ)..(9/4 : ℝ), (X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 +
        W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4) / (5 * t) ≤
      ∫ t in (11/5 : ℝ)..(9/4 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (11/5 : ℝ)..(9/4 : ℝ), (X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 +
        W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (11/5 : ℝ)..(9/4 : ℝ), (X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 +
        W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (11/5:ℝ) ≤ 9/4)] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (11/5 : ℝ)..(9/4 : ℝ), (X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 +
        W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4) / t =
      (X - Y * (89/40) + Z * (89/40) ^ 2 - W * (89/40) ^ 3 + V * (89/40) ^ 4) * log ((9/4) / (11/5)) +
        (Y - 2 * Z * (89/40) + 3 * W * (89/40) ^ 2 - 4 * V * (89/40) ^ 3) * ((9/4) - (11/5)) +
        (Z - 3 * W * (89/40) + 6 * V * (89/40) ^ 2) * ((9/4) ^ 2 - (11/5) ^ 2) / 2 +
        (W - 4 * V * (89/40)) * ((9/4) ^ 3 - (11/5) ^ 3) / 3 +
        V * ((9/4) ^ 4 - (11/5) ^ 4) / 4 :=
    integral_envelope (a := (11/5:ℝ)) (b := (9/4:ℝ)) (m := (89/40:ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) (by norm_num) (by norm_num)
  set L0 : ℝ := log (45/44) with hL0
  have hL0eq : log ((9/4) / (11/5)) = L0 := by rw [hL0]; norm_num
  set J1 : ℝ := (1/20) - (89/40) * L0 with hJ1
  set J2 : ℝ := (89/40) ^ 2 * L0 - 2 * (89/40) * (1/20) + (((9/4) ^ 2 - (11/5) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(89/40) ^ 3 * L0 + 3 * (89/40) ^ 2 * (1/20) - 3 * (89/40) * (((9/4) ^ 2 - (11/5) ^ 2) / 2) +
    (((9/4) ^ 3 - (11/5) ^ 3) / 3) with hJ3
  set J4 : ℝ := (89/40) ^ 4 * L0 - 4 * (89/40) ^ 3 * (1/20) + 6 * (89/40) ^ 2 * (((9/4) ^ 2 - (11/5) ^ 2) / 2) -
    4 * (89/40) * (((9/4) ^ 3 - (11/5) ^ 3) / 3) + (((9/4) ^ 4 - (11/5) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (89/40) + Z * (89/40) ^ 2 - W * (89/40) ^ 3 + V * (89/40) ^ 4) *
        log ((9/4) / (11/5)) +
        (Y - 2 * Z * (89/40) + 3 * W * (89/40) ^ 2 - 4 * V * (89/40) ^ 3) * ((9/4) - (11/5)) +
        (Z - 3 * W * (89/40) + 6 * V * (89/40) ^ 2) * ((9/4) ^ 2 - (11/5) ^ 2) / 2 +
        (W - 4 * V * (89/40)) * ((9/4) ^ 3 - (11/5) ^ 3) / 3 +
        V * ((9/4) ^ 4 - (11/5) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_45_44_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_45_44_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_45_44_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_45_44_bounds.1]
  have hbp1 : (2.8323210 : ℝ) * L0 ≤ X * L0 := by
    have hx : (2.8323210 : ℝ) ≤ X := by
      rw [hX]
      exact ker_X_1
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_45_44_bounds.1]))
  have hbp2 : (1.917 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.917 : ℝ) := by
      rw [hY]
      exact ker_B_1
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-0.69 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-0.69 : ℝ) ≤ Z := by
      rw [hZ]
      exact ker_C_1
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (-0.51 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (-0.51 : ℝ) := by
      rw [hW1]
      exact ker_D_1
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (2.8323210 : ℝ) * L0 + (1.917) * J1 +
        (-0.69) * J2 + (-0.51) * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (2545717663/200000000000 : ℝ) * 5 ≤
      (2.8323210 : ℝ) * L0 + (1.917) * J1 +
        (-0.69) * J2 + (-0.51) * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_45_44_bounds.1
    have hb2 := log_45_44_bounds.2
    linarith [hb, hb2]
  calc (2545717663/200000000000 : ℝ)
      ≤ (1/5) * ((2.8323210 : ℝ) * L0 + (1.917) * J1 +
        (-0.69) * J2 + (-0.51) * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (89/40) + Z * (89/40) ^ 2 - W * (89/40) ^ 3 + V * (89/40) ^ 4) *
          log ((9/4) / (11/5)) +
          (Y - 2 * Z * (89/40) + 3 * W * (89/40) ^ 2 - 4 * V * (89/40) ^ 3) * ((9/4) - (11/5)) +
          (Z - 3 * W * (89/40) + 6 * V * (89/40) ^ 2) * ((9/4) ^ 2 - (11/5) ^ 2) / 2 +
          (W - 4 * V * (89/40)) * ((9/4) ^ 3 - (11/5) ^ 3) / 3 +
          V * ((9/4) ^ 4 - (11/5) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (11/5 : ℝ)..(9/4 : ℝ), (X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 +
          W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (11/5 : ℝ)..(9/4 : ℝ), (X + Y * (t - 89/40) + Z * (t - 89/40) ^ 2 +
          W * (t - 89/40) ^ 3 + V * (t - 89/40) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (11/5 : ℝ)..(9/4 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (11/5 : ℝ)..(9/4 : ℝ), tableKernel 1 t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (11/5:ℝ) ≤ 9/4)] at ht
        have h := tableKernel_one_eq (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [h]

/-! ## The two half panel bounds -/

set_option maxHeartbeats 2000000 in
private theorem panel_right :
    (6431105843/500000000000 : ℝ) ≤ ∫ t in (9/4 : ℝ)..(23/10 : ℝ), tableKernel 1 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (77674597/2500000)) * sigma0 s + 4 * log (s + 1) -
        2 * log (350/100 - s) + (450/100) * (log (350/100 - s) / (450/100 - s)) -
        log (11096371/1250000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) * (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) +
        4 / (s + 1) + 2 / (350/100 - s) +
        (450/100) * (-1 / ((350/100 - s) * (450/100 - s)) +
          log (350/100 - s) / (450/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (350/100 - s) ^ 2 +
        (450/100) * (-1 / ((350/100 - s) ^ 2 * (450/100 - s)) -
          2 / ((350/100 - s) * (450/100 - s) ^ 2) +
          2 * log (350/100 - s) / (450/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (350/100 - s) ^ 3 +
        (450/100) * (-2 / ((350/100 - s) ^ 3 * (450/100 - s)) -
          3 / ((350/100 - s) ^ 2 * (450/100 - s) ^ 2) -
          6 / ((350/100 - s) * (450/100 - s) ^ 3) +
          6 * log (350/100 - s) / (450/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (77674597/2500000)) *
          (-2 / ((s + 2) ^ 3 * (s + 1) ^ 2) - 2 / ((s + 2) ^ 2 * (s + 1) ^ 3) +
            3 / ((s + 2) ^ 2 * (s + 1) ^ 2) + 8 / ((s + 2) * (s + 1) ^ 3) -
            6 * log ((s + 2) / 3) / (s + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (s + 1) ^ 4 + 12 / (350/100 - s) ^ 4 +
        (450/100) * (-6 / ((350/100 - s) ^ 4 * (450/100 - s)) -
          8 / ((350/100 - s) ^ 3 * (450/100 - s) ^ 2) -
          12 / ((350/100 - s) ^ 2 * (450/100 - s) ^ 3) -
          24 / ((350/100 - s) * (450/100 - s) ^ 4) +
          24 * log (350/100 - s) / (450/100 - s) ^ 5) with hK4
  have htay := taylor_cubic_lower (F := Fl) (F1 := K1) (F2 := K2) (F3 := K3) (F4 := K4)
    (a := (9/4 : ℝ)) (b := (23/10 : ℝ)) (m := (91/40 : ℝ)) (L := (-19 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by
      simpa only [hFl, hK1] using ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK1, hK2] using ker_hasDerivAt2 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK2, hK3] using ker_hasDerivAt3 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK3, hK4] using ker_hasDerivAt4 (by linarith [ht.1]) (by linarith [ht.2]) hK)
    (fun t ht => by
      simpa only [hK4] using ker_F4_lower (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set X : ℝ := Fl (91/40) with hX
  set Y : ℝ := K1 (91/40) with hY
  set Z : ℝ := K2 (91/40) / 2 with hZ
  set W : ℝ := K3 (91/40) / 6 with hW1
  set V : ℝ := (-19 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (9/4 : ℝ) (23/10),
      X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 + W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW1, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 +
      W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4) / (5 * t)) volume (9/4) (23/10) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (9/4:ℝ) ≤ 23/10)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (9/4 : ℝ) (23/10 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (9/4) (23/10) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (9/4:ℝ) ≤ 23/10)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (9/4 : ℝ)..(23/10 : ℝ), (X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 +
        W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4) / (5 * t) ≤
      ∫ t in (9/4 : ℝ)..(23/10 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (9/4 : ℝ)..(23/10 : ℝ), (X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 +
        W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (9/4 : ℝ)..(23/10 : ℝ), (X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 +
        W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (9/4:ℝ) ≤ 23/10)] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (9/4 : ℝ)..(23/10 : ℝ), (X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 +
        W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4) / t =
      (X - Y * (91/40) + Z * (91/40) ^ 2 - W * (91/40) ^ 3 + V * (91/40) ^ 4) * log ((23/10) / (9/4)) +
        (Y - 2 * Z * (91/40) + 3 * W * (91/40) ^ 2 - 4 * V * (91/40) ^ 3) * ((23/10) - (9/4)) +
        (Z - 3 * W * (91/40) + 6 * V * (91/40) ^ 2) * ((23/10) ^ 2 - (9/4) ^ 2) / 2 +
        (W - 4 * V * (91/40)) * ((23/10) ^ 3 - (9/4) ^ 3) / 3 +
        V * ((23/10) ^ 4 - (9/4) ^ 4) / 4 :=
    integral_envelope (a := (9/4:ℝ)) (b := (23/10:ℝ)) (m := (91/40:ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) (by norm_num) (by norm_num)
  set L0 : ℝ := log (46/45) with hL0
  have hL0eq : log ((23/10) / (9/4)) = L0 := by rw [hL0]; norm_num
  set J1 : ℝ := (1/20) - (91/40) * L0 with hJ1
  set J2 : ℝ := (91/40) ^ 2 * L0 - 2 * (91/40) * (1/20) + (((23/10) ^ 2 - (9/4) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(91/40) ^ 3 * L0 + 3 * (91/40) ^ 2 * (1/20) - 3 * (91/40) * (((23/10) ^ 2 - (9/4) ^ 2) / 2) +
    (((23/10) ^ 3 - (9/4) ^ 3) / 3) with hJ3
  set J4 : ℝ := (91/40) ^ 4 * L0 - 4 * (91/40) ^ 3 * (1/20) + 6 * (91/40) ^ 2 * (((23/10) ^ 2 - (9/4) ^ 2) / 2) -
    4 * (91/40) * (((23/10) ^ 3 - (9/4) ^ 3) / 3) + (((23/10) ^ 4 - (9/4) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (91/40) + Z * (91/40) ^ 2 - W * (91/40) ^ 3 + V * (91/40) ^ 4) *
        log ((23/10) / (9/4)) +
        (Y - 2 * Z * (91/40) + 3 * W * (91/40) ^ 2 - 4 * V * (91/40) ^ 3) * ((23/10) - (9/4)) +
        (Z - 3 * W * (91/40) + 6 * V * (91/40) ^ 2) * ((23/10) ^ 2 - (9/4) ^ 2) / 2 +
        (W - 4 * V * (91/40)) * ((23/10) ^ 3 - (9/4) ^ 3) / 3 +
        V * ((23/10) ^ 4 - (9/4) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_46_45_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_46_45_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_46_45_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_46_45_bounds.1]
  have hbp1 : (2.926371 : ℝ) * L0 ≤ X * L0 := by
    have hx : (2.926371 : ℝ) ≤ X := by
      rw [hX]
      exact ker_X_2
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_46_45_bounds.1]))
  have hbp2 : (1.845 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.845 : ℝ) := by
      rw [hY]
      exact ker_B_2
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-0.7722 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-0.7722 : ℝ) ≤ Z := by
      rw [hZ]
      exact ker_C_2
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (-0.59 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (-0.59 : ℝ) := by
      rw [hW1]
      exact ker_D_2
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (2.926371 : ℝ) * L0 + (1.845) * J1 +
        (-0.7722) * J2 + (-0.59) * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (6431105843/500000000000 : ℝ) * 5 ≤
      (2.926371 : ℝ) * L0 + (1.845) * J1 +
        (-0.7722) * J2 + (-0.59) * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_46_45_bounds.1
    have hb2 := log_46_45_bounds.2
    linarith [hb, hb2]
  calc (6431105843/500000000000 : ℝ)
      ≤ (1/5) * ((2.926371 : ℝ) * L0 + (1.845) * J1 +
        (-0.7722) * J2 + (-0.59) * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (91/40) + Z * (91/40) ^ 2 - W * (91/40) ^ 3 + V * (91/40) ^ 4) *
          log ((23/10) / (9/4)) +
          (Y - 2 * Z * (91/40) + 3 * W * (91/40) ^ 2 - 4 * V * (91/40) ^ 3) * ((23/10) - (9/4)) +
          (Z - 3 * W * (91/40) + 6 * V * (91/40) ^ 2) * ((23/10) ^ 2 - (9/4) ^ 2) / 2 +
          (W - 4 * V * (91/40)) * ((23/10) ^ 3 - (9/4) ^ 3) / 3 +
          V * ((23/10) ^ 4 - (9/4) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (9/4 : ℝ)..(23/10 : ℝ), (X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 +
          W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (9/4 : ℝ)..(23/10 : ℝ), (X + Y * (t - 91/40) + Z * (t - 91/40) ^ 2 +
          W * (t - 91/40) ^ 3 + V * (t - 91/40) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (9/4 : ℝ)..(23/10 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (9/4 : ℝ)..(23/10 : ℝ), tableKernel 1 t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (9/4:ℝ) ≤ 23/10)] at ht
        have h := tableKernel_one_eq (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [h]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[11/5, 9/4]` of `a_{2,2}`:
quadrature value 0.012728618695, stated bound leaves 3.04e-08. MEDIUM. -/
theorem leaf_left :
    (2545717663/200000000000 : ℝ) ≤ ∫ t in (11/5 : ℝ)..(9/4 : ℝ), tableKernel 1 t :=
  panel_left

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, right half panel `[9/4, 23/10]` of `a_{2,2}`:
quadrature value 0.012862242064, stated bound leaves 3.04e-08. MEDIUM. -/
theorem leaf_right :
    (6431105843/500000000000 : ℝ) ≤ ∫ t in (9/4 : ℝ)..(23/10 : ℝ), tableKernel 1 t :=
  panel_right

/-- `Burst9Matrix.entry_1_1` from the three leaves: additivity of the integral at `9/4`. -/
theorem entry_1_1_of_leaves : (candidateMatrixQ 1 1 : ℝ) ≤ integralMatrix 1 1 := by
  have hc : (candidateMatrixQ 1 1 : ℝ) = (63977/2500000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 1 1 = ∫ t in (11/5 : ℝ)..(23/10 : ℝ), tableKernel 1 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 1) volume (11/5 : ℝ) (9/4 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 1) volume (9/4 : ℝ) (23/10 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (63977/2500000 : ℝ) ≤ (2545717663/200000000000 : ℝ) + (6431105843/500000000000 : ℝ) := by norm_num
  linarith

end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_1