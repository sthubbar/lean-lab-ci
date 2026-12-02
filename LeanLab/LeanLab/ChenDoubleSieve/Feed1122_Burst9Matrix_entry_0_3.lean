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
The certified bound is a cubic Taylor expansion of the reduced kernel `Fl = 5 t * tableKernel 0` at each
half panel midpoint, with a Lagrange remainder from a lower bound on the fourth derivative, exact
evaluation of the polynomial-over-`t` integral, and decimal enclosures for the remaining logarithms
(the toolkit of `Feed1122_Burst9Matrix_entry_5_0_p2_kit`, plus the row-0 form of the same scheme as in
`Feed1122_Burst9Matrix_entry_2_2`).
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_0_3

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Wu04Functional
open LeanLab.ChenDoubleSieve.Wu04Integral (sigma sigma0 logLower logUpper)
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit
open scoped Topology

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

/-! ## Generic interval, derivative and Taylor utilities -/

/-- `∫ 1/x dx = log (b/a)` on a positive interval. -/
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

/-! ## Decimal enclosures of the logarithms -/

/-- Two-sided decimal enclosure of `log (137/40)`. -/
private theorem log_137_40_bounds :
    (1.23110147160850773 : ℝ) ≤ log (137/40) ∧ log (137/40) ≤ (1.23110147174850788 : ℝ) := by
  have h1 : log (137/40 : ℝ) = log (2 ^ 4) + log ((5 : ℝ)⁻¹) + log (137/128) := by
    rw [show (137/40 : ℝ) = 2 ^ 4 * ((5 : ℝ)⁻¹) * (137/128) by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (137/40 : ℝ) = 4 * log 2 - log 5 + log (137/128 : ℝ) := by
    rw [h1, Real.log_pow, Real.log_inv]
    push_cast
    ring
  have h := log_enclosure (y := (137/128 : ℝ)) (x := (9/265 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1, log_five_bounds.2]
  · rw [hkey]; linarith [h.2, log_two_bounds.2, log_five_bounds.1]

/-- Two-sided decimal enclosure of `log (59/40)`. -/
private theorem log_59_40_bounds :
    (0.388657989783618765 : ℝ) ≤ log (59/40) ∧ log (59/40) ≤ (0.388657989803618766 : ℝ) := by
  have h1 : log (59/40 : ℝ) = log 3 + log ((2 : ℝ)⁻¹) + log ((60/59 : ℝ)⁻¹) := by
    rw [show (59/40 : ℝ) = 3 * ((2 : ℝ)⁻¹) * ((60/59 : ℝ)⁻¹) by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (59/40 : ℝ) = log 3 - log 2 - log (60/59 : ℝ) := by
    rw [h1, Real.log_inv, Real.log_inv]
    ring
  have h := log_enclosure (y := (60/59 : ℝ)) (x := (1/119 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 4
  constructor
  · rw [hkey]; linarith [h.2, log_three_bounds.1, log_two_bounds.2]
  · rw [hkey]; linarith [h.1, log_three_bounds.2, log_two_bounds.1]

/-- Two-sided decimal enclosure of `log (223/200)`. -/
private theorem log_223_200_bounds :
    (0.108854404912082075 : ℝ) ≤ log (223/200) ∧ log (223/200) ≤ (0.108854404912082149 : ℝ) := by
  have h := log_enclosure (y := (223/200 : ℝ)) (x := (23/423 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (139/40)`. -/
private theorem log_139_40_bounds :
    (1.24559447900864548 : ℝ) ≤ log (139/40) ∧ log (139/40) ≤ (1.24559447901864908 : ℝ) := by
  have hkey : log (139/40 : ℝ) = log 3 + log (139/120 : ℝ) := by
    rw [show (139/40 : ℝ) = 3 * (139/120) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have h := log_enclosure (y := (139/120 : ℝ)) (x := (19/259 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · rw [hkey]; linarith [h.1, log_three_bounds.1]
  · rw [hkey]; linarith [h.2, log_three_bounds.2]

/-- Two-sided decimal enclosure of `log (179/120)`. -/
private theorem log_179_120_bounds :
    (0.399894063050544617 : ℝ) ≤ log (179/120) ∧ log (179/120) ≤ (0.399894063070544621 : ℝ) := by
  have h1 : log (179/120 : ℝ) = log 3 + log ((2 : ℝ)⁻¹) + log ((180/179 : ℝ)⁻¹) := by
    rw [show (179/120 : ℝ) = 3 * ((2 : ℝ)⁻¹) * ((180/179 : ℝ)⁻¹) by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (179/120 : ℝ) = log 3 - log 2 - log (180/179 : ℝ) := by
    rw [h1, Real.log_inv, Real.log_inv]
    ring
  have h := log_enclosure (y := (180/179 : ℝ)) (x := (1/359 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · rw [hkey]; linarith [h.2, log_three_bounds.1, log_two_bounds.2]
  · rw [hkey]; linarith [h.1, log_three_bounds.2, log_two_bounds.1]

/-- Two-sided decimal enclosure of `log (213/200)`. -/
private theorem log_213_200_bounds :
    (0.0629747991613884352 : ℝ) ≤ log (213/200) ∧ log (213/200) ≤ (0.0629747991613884354 : ℝ) := by
  have h := log_enclosure (y := (213/200 : ℝ)) (x := (13/413 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (49/48)`. -/
private theorem log_49_48_bounds :
    (0.0206192872027321447 : ℝ) ≤ log (49/48) ∧ log (49/48) ≤ (0.0206192872027569004 : ℝ) := by
  have h := log_enclosure (y := (49/48 : ℝ)) (x := (1/97 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (50/49)`. -/
private theorem log_50_49_bounds :
    (0.0202027073175163827 : ℝ) ≤ log (50/49) ∧ log (50/49) ≤ (0.0202027073175378427 : ℝ) := by
  have h := log_enclosure (y := (50/49 : ℝ)) (x := (1/99 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 3
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Two-sided decimal enclosure of `log (1024 / (22972653/781250))`. -/
private theorem log_c_bounds :
    (3.55030721911035594 : ℝ) ≤ log (1024 / (22972653/781250)) ∧ log (1024 / (22972653/781250)) ≤ (3.55030721916035595 : ℝ) := by
  have h1 : log (1024 / (22972653/781250) : ℝ) = log (2 ^ 5) + log (25000000/22972653) := by
    rw [show (1024 / (22972653/781250) : ℝ) = 2 ^ 5 * (25000000/22972653) by norm_num,
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (1024 / (22972653/781250) : ℝ) = 5 * log 2 + log (25000000/22972653 : ℝ) := by
    rw [h1, Real.log_pow]
    push_cast
    ring
  have h := log_enclosure (y := (25000000/22972653 : ℝ)) (x := (2027347/47972653 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 6
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1]
  · rw [hkey]; linarith [h.2, log_two_bounds.2]

/-- Two-sided decimal enclosure of `log (1038312/125000)`. -/
private theorem log_const_bounds :
    (2.11703785926385159 : ℝ) ≤ log (1038312/125000) ∧ log (1038312/125000) ≤ (2.1170378592938516 : ℝ) := by
  have h1 : log (1038312/125000 : ℝ) = log (2 ^ 3) + log (129789/125000) := by
    rw [show (1038312/125000 : ℝ) = 2 ^ 3 * (129789/125000) by norm_num,
      Real.log_mul (by positivity) (by positivity)]
  have hkey : log (1038312/125000 : ℝ) = 3 * log 2 + log (129789/125000 : ℝ) := by
    rw [h1, Real.log_pow]
    push_cast
    ring
  have h := log_enclosure (y := (129789/125000 : ℝ)) (x := (4789/254789 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 5
  constructor
  · rw [hkey]; linarith [h.1, log_two_bounds.1]
  · rw [hkey]; linarith [h.2, log_two_bounds.2]

/-! ## `sigma` and `sigma0` enclosures at the two half panel midpoints -/

private theorem sig_lo_1 : (0.101948844207078315 : ℝ) ≤ sigma 3 (177/40) (137/40) := by
  have h := sigma_lower_bound (a := 3) (b := (177/40)) (c := (137/40)) (m := (217/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((177/40) : ℝ) - 1 = (137/40) by norm_num] at h
  rw [show ((177/40) : ℝ) / 3 = (59/40 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (137/40)) (m := (217/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_137_40_bounds
  have hB := log_59_40_bounds
  have hAB1 : (1.23110147160850773 * 0.388657989783618765 : ℝ) ≤ log (137/40) * 0.388657989783618765 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num)
  have hAB2 : log (137/40) * (0.388657989783618765 : ℝ) ≤ log (137/40) * log (59/40) :=
    mul_le_mul_of_nonneg_left hB.1 (by linarith [hA.1])
  have hAB : (1.23110147160850773 * 0.388657989783618765 : ℝ) ≤ log (137/40) * log (59/40) := le_trans hAB1 hAB2
  have hu : ((-1447173276124747834461473342579/977015952079360067347602084648) * 1.23110147174850788 : ℝ) ≤ ((-1447173276124747834461473342579/977015952079360067347602084648) : ℝ) * log (137/40) :=
    mul_le_mul_of_nonpos_left hA.2 (by norm_num : ((-1447173276124747834461473342579/977015952079360067347602084648) : ℝ) ≤ 0)
  have hv : ((133431026778927918168829603054/122126994009920008418450260581) * 0.69314718055 : ℝ) ≤ ((133431026778927918168829603054/122126994009920008418450260581) : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (by norm_num : (0 : ℝ) ≤ ((133431026778927918168829603054/122126994009920008418450260581) : ℝ))
  have hnum : (0.101948844207078315 : ℝ) ≤ 1.23110147160850773 * 0.388657989783618765 + (-1447173276124747834461473342579/977015952079360067347602084648) * 1.23110147174850788 + (133431026778927918168829603054/122126994009920008418450260581) * 0.69314718055 + ((432383234596899369990273331892381/626918569250922709881378004315800) : ℝ) := by
    norm_num
  linarith [h, hAB, hu, hv, hnum]

/-- `sigma_upper_bound` instance at `sigma 3 (177/40) (137/40)`. -/
private theorem sig_hi_1 : sigma 3 (177/40) (137/40) ≤ (0.101948856693127705 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := (177/40)) (c := (137/40)) (m := (217/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((177/40) : ℝ) - 1 = (137/40) by norm_num] at h
  rw [show ((177/40) : ℝ) / 3 = (59/40 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (137/40)) (m := (217/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_137_40_bounds
  have hB := log_59_40_bounds
  have hAB1 : log (137/40) * log (59/40) ≤ 1.23110147174850788 * log (59/40 : ℝ) :=
    mul_le_mul_of_nonneg_right hA.2 (le_trans (by norm_num : (0 : ℝ) ≤ 0.388657989783618765) hB.1)
  have hAB2 : 1.23110147174850788 * log (59/40 : ℝ) ≤ (1.23110147174850788 * 0.388657989803618766 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by norm_num)
  have hAB : log (137/40) * log (59/40) ≤ (1.23110147174850788 * 0.388657989803618766 : ℝ) := le_trans hAB1 hAB2
  have hu : ((-7235866235498333857835026856257/4885079760396800336738010423240) : ℝ) * log (137/40) ≤ ((-7235866235498333857835026856257/4885079760396800336738010423240) * 1.23110147160850773 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1 (by norm_num : ((-7235866235498333857835026856257/4885079760396800336738010423240) : ℝ) ≤ 0)
  have hv : ((133431024660308862483102013906/122126994009920008418450260581) : ℝ) * log 2 ≤ ((133431024660308862483102013906/122126994009920008418450260581) * 0.69314718056 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2 (by norm_num : (0 : ℝ) ≤ ((133431024660308862483102013906/122126994009920008418450260581) : ℝ))
  have hnum : (1.23110147174850788 * 0.388657989803618766 + (-7235866235498333857835026856257/4885079760396800336738010423240) * 1.23110147160850773 + (133431024660308862483102013906/122126994009920008418450260581) * 0.69314718056 + ((432383226848050173819724674583571/626918569250922709881378004315800) : ℝ)) ≤ (0.101948856693127705 : ℝ) := by
    norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig0_lo_1 : (0.123081050004061376 : ℝ) ≤ sigma0 (97/40) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.101948844207078315 : ℝ) ≤ sigma 3 ((97/40 : ℝ) + 2) ((97/40 : ℝ) + 1) := by
    rw [show (97/40 : ℝ) + 2 = 177/40 by norm_num,
      show (97/40 : ℝ) + 1 = 137/40 by norm_num]
    exact sig_lo_1
  have hspos : (0 : ℝ) ≤ (0.101948844207078315 : ℝ) := by norm_num
  have h1 : (0.123081050004061376 : ℝ) ≤ (0.101948844207078315 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.101948844207078315 : ℝ) / (0.828306585 : ℝ) ≤ (0.101948844207078315 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.101948844207078315 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 ((97/40 : ℝ) + 2) ((97/40 : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_1 : sigma0 (97/40) ≤ (0.123081066564185737 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 ((97/40 : ℝ) + 2) ((97/40 : ℝ) + 1) ≤ (0.101948856693127705 : ℝ) := by
    rw [show (97/40 : ℝ) + 2 = 177/40 by norm_num,
      show (97/40 : ℝ) + 1 = 137/40 by norm_num]
    exact sig_hi_1
  have hspos : (0 : ℝ) ≤ (0.101948856693127705 : ℝ) := by norm_num
  have h1 : sigma 3 ((97/40 : ℝ) + 2) ((97/40 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.101948856693127705 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.101948856693127705 : ℝ) / (1 - sigma 3 5 4) ≤ (0.101948856693127705 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.101948856693127705 : ℝ) / (0.828306575 : ℝ) ≤ (0.123081066564185737 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

/-- `sigma_lower_bound` instance at `sigma 3 (179/40) (139/40)`. -/
private theorem sig_lo_2 : (0.107663042869814865 : ℝ) ≤ sigma 3 (179/40) (139/40) := by
  have h := sigma_lower_bound (a := 3) (b := (179/40)) (c := (139/40)) (m := (219/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((179/40) : ℝ) - 1 = (139/40) by norm_num] at h
  rw [show ((179/40) : ℝ) / 3 = (179/120 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (139/40)) (m := (219/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_139_40_bounds
  have hB := log_179_120_bounds
  have hAB1 : (1.24559447900864548 * 0.399894063050544617 : ℝ) ≤ log (139/40) * 0.399894063050544617 :=
    mul_le_mul_of_nonneg_right hA.1 (by norm_num)
  have hAB2 : log (139/40) * (0.399894063050544617 : ℝ) ≤ log (139/40) * log (179/120) :=
    mul_le_mul_of_nonneg_left hB.1 (by linarith [hA.1])
  have hAB : (1.24559447900864548 * 0.399894063050544617 : ℝ) ≤ log (139/40) * log (179/120) := le_trans hAB1 hAB2
  have hu : ((-70634107010093987094638400009703/47334336898057125602995477448280) * 1.24559447901864908 : ℝ) ≤ ((-70634107010093987094638400009703/47334336898057125602995477448280) : ℝ) * log (139/40) :=
    mul_le_mul_of_nonpos_left hA.2 (by norm_num : ((-70634107010093987094638400009703/47334336898057125602995477448280) : ℝ) ≤ 0)
  have hv : ((1292634657498198966390097232138/1183358422451428140074886936207) * 0.69314718055 : ℝ) ≤ ((1292634657498198966390097232138/1183358422451428140074886936207) : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (by norm_num : (0 : ℝ) ≤ ((1292634657498198966390097232138/1183358422451428140074886936207) : ℝ))
  have hnum : (0.107663042869814865 : ℝ) ≤ 1.24559447900864548 * 0.399894063050544617 + (-70634107010093987094638400009703/47334336898057125602995477448280) * 1.24559447901864908 + (1292634657498198966390097232138/1183358422451428140074886936207) * 0.69314718055 + ((116634187684791444303594648638750759/164013477351767940214379329358290200) : ℝ) := by
    norm_num
  linarith [h, hAB, hu, hv, hnum]

/-- `sigma_upper_bound` instance at `sigma 3 (179/40) (139/40)`. -/
private theorem sig_hi_2 : sigma 3 (179/40) (139/40) ≤ (0.107663060197717245 : ℝ) := by
  have h := sigma_upper_bound (a := 3) (b := (179/40)) (c := (139/40)) (m := (219/80))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 11
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((179/40) : ℝ) - 1 = (139/40) by norm_num] at h
  rw [show ((179/40) : ℝ) / 3 = (179/120 : ℝ) by norm_num] at h
  simp only [integral_log_mul_sub_pow (a := 2) (b := (139/40)) (m := (219/80))
    (by norm_num) (by norm_num)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  ring_nf at h
  have hA := log_139_40_bounds
  have hB := log_179_120_bounds
  have hAB1 : log (139/40) * log (179/120) ≤ 1.24559447901864908 * log (179/120 : ℝ) :=
    mul_le_mul_of_nonneg_right hA.2 (le_trans (by norm_num : (0 : ℝ) ≤ 0.399894063050544617) hB.1)
  have hAB2 : 1.24559447901864908 * log (179/120 : ℝ) ≤ (1.24559447901864908 * 0.399894063070544621 : ℝ) :=
    mul_le_mul_of_nonneg_left hB.2 (by norm_num)
  have hAB : log (139/40) * log (179/120) ≤ (1.24559447901864908 * 0.399894063070544621 : ℝ) := le_trans hAB1 hAB2
  have hu : ((-70634105073543142950463620134041/47334336898057125602995477448280) : ℝ) * log (139/40) ≤ ((-70634105073543142950463620134041/47334336898057125602995477448280) * 1.24559447900864548 : ℝ) :=
    mul_le_mul_of_nonpos_left hA.1 (by norm_num : ((-70634105073543142950463620134041/47334336898057125602995477448280) : ℝ) ≤ 0)
  have hv : ((1292634629634158043452330615222/1183358422451428140074886936207) : ℝ) * log 2 ≤ ((1292634629634158043452330615222/1183358422451428140074886936207) * 0.69314718056 : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2 (by norm_num : (0 : ℝ) ≤ ((1292634629634158043452330615222/1183358422451428140074886936207) : ℝ))
  have hnum : (1.24559447901864908 * 0.399894063070544621 + (-70634105073543142950463620134041/47334336898057125602995477448280) * 1.24559447900864548 + (1292634629634158043452330615222/1183358422451428140074886936207) * 0.69314718056 + ((116634184836598841263203489474139529/164013477351767940214379329358290200) : ℝ)) ≤ (0.107663060197717245 : ℝ) := by
    norm_num
  linarith [h, hAB, hu, hv, hnum]

private theorem sig0_lo_2 : (0.129979701742700578 : ℝ) ≤ sigma0 (99/40) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hs : (0.107663042869814865 : ℝ) ≤ sigma 3 ((99/40 : ℝ) + 2) ((99/40 : ℝ) + 1) := by
    rw [show (99/40 : ℝ) + 2 = 179/40 by norm_num,
      show (99/40 : ℝ) + 1 = 139/40 by norm_num]
    exact sig_lo_2
  have hspos : (0 : ℝ) ≤ (0.107663042869814865 : ℝ) := by norm_num
  have h1 : (0.129979701742700578 : ℝ) ≤ (0.107663042869814865 : ℝ) / (0.828306585 : ℝ) := by norm_num
  have h2 : (0.107663042869814865 : ℝ) / (0.828306585 : ℝ) ≤ (0.107663042869814865 : ℝ) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul_of_nonneg_left hKhi hspos
  have h3 : (0.107663042869814865 : ℝ) / (1 - sigma 3 5 4) ≤
      sigma 3 ((99/40 : ℝ) + 2) ((99/40 : ℝ) + 1) / (1 - sigma 3 5 4) :=
    div_le_div_of_nonneg_right hs hK.le
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

private theorem sig0_hi_2 : sigma0 (99/40) ≤ (0.129979724231595343 : ℝ) := by
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hs : sigma 3 ((99/40 : ℝ) + 2) ((99/40 : ℝ) + 1) ≤ (0.107663060197717245 : ℝ) := by
    rw [show (99/40 : ℝ) + 2 = 179/40 by norm_num,
      show (99/40 : ℝ) + 1 = 139/40 by norm_num]
    exact sig_hi_2
  have hspos : (0 : ℝ) ≤ (0.107663060197717245 : ℝ) := by norm_num
  have h1 : sigma 3 ((99/40 : ℝ) + 2) ((99/40 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
      (0.107663060197717245 : ℝ) / (1 - sigma 3 5 4) := div_le_div_of_nonneg_right hs hK.le
  have h2 : (0.107663060197717245 : ℝ) / (1 - sigma 3 5 4) ≤ (0.107663060197717245 : ℝ) / (0.828306575 : ℝ) := by
    rw [div_le_div_iff₀ hK (by norm_num)]
    exact mul_le_mul_of_nonneg_left hKlo hspos
  have h3 : (0.107663060197717245 : ℝ) / (0.828306575 : ℝ) ≤ (0.129979724231595343 : ℝ) := by norm_num
  unfold LeanLab.ChenDoubleSieve.Wu04Integral.sigma0
  exact le_trans h1 (le_trans h2 h3)

/-! ## The reduced kernel and its first four derivatives -/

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
/-- The reduced kernel `F` of `tableKernel 0` on `[12/5, 5/2]`. -/
private theorem ker_hasDerivAt {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 5/2) (hK : 0 < 1 - sigma 3 5 4) :
    HasDerivAt (fun s : ℝ => log (1024 / (22972653/781250)) * sigma0 s + 4 * log (s + 1) -
        2 * log (354/100 - s) + (454/100) * (log (354/100 - s) / (454/100 - s)) -
        log (1038312/125000))
      (log (1024 / (22972653/781250)) * (log ((t + 2) / 3) / (t + 1)) / (1 - sigma 3 5 4) +
        4 / (t + 1) + 2 / (354/100 - t) +
        (454/100) * (-1 / ((354/100 - t) * (454/100 - t)) +
          log (354/100 - t) / (454/100 - t) ^ 2)) t := by
  have hu : (0 : ℝ) < 354/100 - t := by linarith
  have hw : (0 : ℝ) < 454/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (354/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (454/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA : HasDerivAt (fun s : ℝ => log (1024 / (22972653/781250)) * sigma0 s)
      (log (1024 / (22972653/781250)) *
        ((log ((t + 2) / 3) / (t + 1)) / (1 - sigma 3 5 4))) t :=
    (sigma0_hasDerivAt ht hK).const_mul _
  have hlog1 : HasDerivAt (fun s : ℝ => log (s + 1)) (1 / (t + 1)) t := by
    have hh : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 := hh.log h1
    simpa using h2
  have hB : HasDerivAt (fun s : ℝ => 4 * log (s + 1)) (4 * (1 / (t + 1))) t := hlog1.const_mul 4
  have h3 : HasDerivAt (fun s : ℝ => 2 * log (354/100 - s)) (2 * (-1 / (354/100 - t))) t :=
    (deriv_shift_log (354/100) t hu).const_mul 2
  have hlogu : HasDerivAt (fun s : ℝ => log (354/100 - s)) (-1 / (354/100 - t)) t :=
    deriv_shift_log (354/100) t hu
  have hws : HasDerivAt (fun s : ℝ => 454/100 - s) (-1) t := (hasDerivAt_id t).const_sub (454/100)
  have hq : HasDerivAt (fun s : ℝ => log (354/100 - s) / (454/100 - s))
      (((-1 / (354/100 - t)) * (454/100 - t) - log (354/100 - t) * (-1)) /
        (454/100 - t) ^ 2) t := hlogu.div hws (ne_of_gt hw)
  have hD : HasDerivAt (fun s : ℝ => (454/100) * (log (354/100 - s) / (454/100 - s)))
      ((454/100) * (((-1 / (354/100 - t)) * (454/100 - t) - log (354/100 - t) * (-1)) /
        (454/100 - t) ^ 2)) t := hq.const_mul _
  have hE : HasDerivAt (fun _ : ℝ => log (1038312/125000)) 0 t := hasDerivAt_const t _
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
    HasDerivAt (fun s : ℝ => log (1024 / (22972653/781250)) *
          (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) + 4 / (s + 1) + 2 / (354/100 - s) +
        (454/100) * (-1 / ((354/100 - s) * (454/100 - s)) +
          log (354/100 - s) / (454/100 - s) ^ 2))
      (log (1024 / (22972653/781250)) *
          ((1 / (t + 2) * (t + 1) - log ((t + 2) / 3)) / (t + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (t + 1) ^ 2 + 2 / (354/100 - t) ^ 2 +
        (454/100) * (-1 / ((354/100 - t) ^ 2 * (454/100 - t)) -
          2 / ((354/100 - t) * (454/100 - t) ^ 2) +
          2 * log (354/100 - t) / (454/100 - t) ^ 3)) t := by
  have hu : (0 : ℝ) < 354/100 - t := by linarith
  have hw : (0 : ℝ) < 454/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (354/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (454/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (hasDerivAt_sigma0' ht hK).const_mul (log (1024 / (22972653/781250)))
  have hB := (deriv_inv_add 1 t (by positivity : (t + 1 : ℝ) ≠ 0)).const_mul 4
  have hC := (deriv_shift_inv (354/100) t hu').const_mul 2
  have hlogu := deriv_shift_log (354/100) t hu
  have hws : HasDerivAt (fun s : ℝ => 454/100 - s) (-1) t := (hasDerivAt_id t).const_sub (454/100)
  have hus : HasDerivAt (fun s : ℝ => 354/100 - s) (-1) t := (hasDerivAt_id t).const_sub (354/100)
  have hAw := hus.mul hws
  have hg1 := (hasDerivAt_const t (-1 : ℝ)).div hAw (mul_ne_zero hu' hw')
  have hw2 : HasDerivAt (fun s : ℝ => (454/100 - s) ^ 2)
      (↑2 * (454/100 - t) ^ (2 - 1) * -1) t := hws.pow 2
  have hg2 := hlogu.div hw2 (pow_ne_zero 2 hw')
  have hD := (hg1.add hg2).const_mul (454/100)
  have hmain := ((hA.add hB).add hC).add hD
  have pA : (354 - t * 100 : ℝ) ≠ 0 := by
    have e : (354 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((354/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (454 - t * 100 : ℝ) ≠ 0 := by
    have e : (454 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (125316 - t * 70800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (125316 - t * 70800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((354/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (206116 - t * 90800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (206116 - t * 90800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (93576664 - t * 61834800 + t ^ 2 * 13620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (93576664 - t * 61834800 + t ^ 2 * 13620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((454/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((454/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (160716 - t * 80800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (160716 - t * 80800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((354/100 - t) * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (72965064 - t * 52754800 + t ^ 2 * 12620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (72965064 - t * 52754800 + t ^ 2 * 12620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((354/100 - t) * (454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (56893464 - t * 44674800 + t ^ 2 * 11620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (56893464 - t * 44674800 + t ^ 2 * 11620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((354/100 - t) ^ 2 * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (20140286256 - t * 21504225600 + t ^ 2 * 8580960000 - t ^ 3 * 1516000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (20140286256 - t * 21504225600 + t ^ 2 * 8580960000 - t ^ 3 * 1516000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) ^ 3 * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) ^ 2 * (454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (33126139056 - t * 31247185600 + t ^ 2 * 11004960000 - t ^ 3 * 1716000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (33126139056 - t * 31247185600 + t ^ 2 * 11004960000 - t ^ 3 * 1716000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) * (454/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((354/100 - t) * (454/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((454/100 - t) ^ 2) ^ 2) := by ring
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
    HasDerivAt (fun s : ℝ => log (1024 / (22972653/781250)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (354/100 - s) ^ 2 +
        (454/100) * (-1 / ((354/100 - s) ^ 2 * (454/100 - s)) -
          2 / ((354/100 - s) * (454/100 - s) ^ 2) +
          2 * log (354/100 - s) / (454/100 - s) ^ 3))
      (log (1024 / (22972653/781250)) *
          (1 / ((t + 2) ^ 2 * (t + 1) ^ 2) - 3 / ((t + 2) * (t + 1) ^ 2) +
            2 * log ((t + 2) / 3) / (t + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (t + 1) ^ 3 + 4 / (354/100 - t) ^ 3 +
        (454/100) * (-2 / ((354/100 - t) ^ 3 * (454/100 - t)) -
          3 / ((354/100 - t) ^ 2 * (454/100 - t) ^ 2) -
          6 / ((354/100 - t) * (454/100 - t) ^ 3) +
          6 * log (354/100 - t) / (454/100 - t) ^ 4)) t := by
  have hu : (0 : ℝ) < 354/100 - t := by linarith
  have hw : (0 : ℝ) < 454/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (354/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (454/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (deriv_S2 ht).const_mul (log (1024 / (22972653/781250))) |>.div_const
    (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 4 / (s + 1) ^ 2)
      ((0 * ((t + 1) ^ 2) - 4 * (↑2 * (t + 1) ^ (2 - 1) * 1)) / ((t + 1) ^ 2) ^ 2) t := by
    have hb2 : HasDerivAt (fun s : ℝ => (s + 1) ^ 2) (↑2 * (t + 1) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).add_const 1).pow 2
    exact (hasDerivAt_const t (4 : ℝ)).div hb2 (pow_ne_zero 2 h1)
  have hC : HasDerivAt (fun s : ℝ => 2 / (354/100 - s) ^ 2)
      ((0 * ((354/100 - t) ^ 2) - 2 * (↑2 * (354/100 - t) ^ (2 - 1) * -1)) /
        ((354/100 - t) ^ 2) ^ 2) t := by
    have hu2 : HasDerivAt (fun s : ℝ => (354/100 - s) ^ 2) (↑2 * (354/100 - t) ^ (2 - 1) * -1) t :=
      ((hasDerivAt_id t).const_sub (354/100)).pow 2
    exact (hasDerivAt_const t (2 : ℝ)).div hu2 (pow_ne_zero 2 hu')
  have hlogu := deriv_shift_log (354/100) t hu
  have hus : HasDerivAt (fun s : ℝ => 354/100 - s) (-1) t := (hasDerivAt_id t).const_sub (354/100)
  have hws : HasDerivAt (fun s : ℝ => 454/100 - s) (-1) t := (hasDerivAt_id t).const_sub (454/100)
  have hu2 : HasDerivAt (fun s : ℝ => (354/100 - s) ^ 2) (↑2 * (354/100 - t) ^ (2 - 1) * -1) t :=
    hus.pow 2
  have hw2 : HasDerivAt (fun s : ℝ => (454/100 - s) ^ 2) (↑2 * (454/100 - t) ^ (2 - 1) * -1) t :=
    hws.pow 2
  have hw3 : HasDerivAt (fun s : ℝ => (454/100 - s) ^ 3) (↑3 * (454/100 - t) ^ (3 - 1) * -1) t :=
    hws.pow 3
  have hA2 := hu2.mul hws
  have hB2 := hus.mul hw2
  have hg1 := (hasDerivAt_const t (-1 : ℝ)).div hA2 (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have hg2 := (hasDerivAt_const t (-2 : ℝ)).div hB2 (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have hw3' : HasDerivAt (fun s : ℝ => (454/100 - s) ^ 3) (↑3 * (454/100 - t) ^ (3 - 1) * -1) t := hw3
  have hg3 := (hlogu.const_mul 2).div hw3' (pow_ne_zero 3 hw')
  have hD := ((hg1.add hg2).add hg3).const_mul (454/100)
  have hmain := ((hA.sub hB).add hC).add hD
  have pA : (354 - t * 100 : ℝ) ≠ 0 := by
    have e : (354 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((354/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (454 - t * 100 : ℝ) ≠ 0 := by
    have e : (454 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (125316 - t * 70800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (125316 - t * 70800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((354/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (206116 - t * 90800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (206116 - t * 90800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (93576664 - t * 61834800 + t ^ 2 * 13620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (93576664 - t * 61834800 + t ^ 2 * 13620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((454/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((454/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (160716 - t * 80800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (160716 - t * 80800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((354/100 - t) * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (72965064 - t * 52754800 + t ^ 2 * 12620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (72965064 - t * 52754800 + t ^ 2 * 12620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((354/100 - t) * (454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (56893464 - t * 44674800 + t ^ 2 * 11620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (56893464 - t * 44674800 + t ^ 2 * 11620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((354/100 - t) ^ 2 * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (20140286256 - t * 21504225600 + t ^ 2 * 8580960000 - t ^ 3 * 1516000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (20140286256 - t * 21504225600 + t ^ 2 * 8580960000 - t ^ 3 * 1516000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) ^ 3 * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) ^ 2 * (454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (33126139056 - t * 31247185600 + t ^ 2 * 11004960000 - t ^ 3 * 1716000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (33126139056 - t * 31247185600 + t ^ 2 * 11004960000 - t ^ 3 * 1716000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) * (454/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((354/100 - t) * (454/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((454/100 - t) ^ 2) ^ 2) := by ring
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
    HasDerivAt (fun s : ℝ => log (1024 / (22972653/781250)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (354/100 - s) ^ 3 +
        (454/100) * (-2 / ((354/100 - s) ^ 3 * (454/100 - s)) -
          3 / ((354/100 - s) ^ 2 * (454/100 - s) ^ 2) -
          6 / ((354/100 - s) * (454/100 - s) ^ 3) +
          6 * log (354/100 - s) / (454/100 - s) ^ 4))
      (log (1024 / (22972653/781250)) *
          (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
            3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
            6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (t + 1) ^ 4 + 12 / (354/100 - t) ^ 4 +
        (454/100) * (-6 / ((354/100 - t) ^ 4 * (454/100 - t)) -
          8 / ((354/100 - t) ^ 3 * (454/100 - t) ^ 2) -
          12 / ((354/100 - t) ^ 2 * (454/100 - t) ^ 3) -
          24 / ((354/100 - t) * (454/100 - t) ^ 4) +
          24 * log (354/100 - t) / (454/100 - t) ^ 5)) t := by
  have hu : (0 : ℝ) < 354/100 - t := by linarith
  have hw : (0 : ℝ) < 454/100 - t := by linarith
  have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (t + 2 : ℝ) ≠ 0 := by positivity
  have hu' : (354/100 - t : ℝ) ≠ 0 := ne_of_gt hu
  have hw' : (454/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hKne : (1 - sigma 3 5 4 : ℝ) ≠ 0 := ne_of_gt hK
  have hA := (deriv_S3 ht).const_mul (log (1024 / (22972653/781250))) |>.div_const
    (1 - sigma 3 5 4)
  have hB : HasDerivAt (fun s : ℝ => 8 / (s + 1) ^ 3)
      ((0 * ((t + 1) ^ 3) - 8 * (↑3 * (t + 1) ^ (3 - 1) * 1)) / ((t + 1) ^ 3) ^ 2) t := by
    have hb3 : HasDerivAt (fun s : ℝ => (s + 1) ^ 3) (↑3 * (t + 1) ^ (3 - 1) * 1) t :=
      ((hasDerivAt_id t).add_const 1).pow 3
    exact (hasDerivAt_const t (8 : ℝ)).div hb3 (pow_ne_zero 3 h1)
  have hC : HasDerivAt (fun s : ℝ => 4 / (354/100 - s) ^ 3)
      ((0 * ((354/100 - t) ^ 3) - 4 * (↑3 * (354/100 - t) ^ (3 - 1) * -1)) /
        ((354/100 - t) ^ 3) ^ 2) t := by
    have hu3 : HasDerivAt (fun s : ℝ => (354/100 - s) ^ 3) (↑3 * (354/100 - t) ^ (3 - 1) * -1) t :=
      ((hasDerivAt_id t).const_sub (354/100)).pow 3
    exact (hasDerivAt_const t (4 : ℝ)).div hu3 (pow_ne_zero 3 hu')
  have hlogu := deriv_shift_log (354/100) t hu
  have hus : HasDerivAt (fun s : ℝ => 354/100 - s) (-1) t := (hasDerivAt_id t).const_sub (354/100)
  have hws : HasDerivAt (fun s : ℝ => 454/100 - s) (-1) t := (hasDerivAt_id t).const_sub (454/100)
  have hu3 : HasDerivAt (fun s : ℝ => (354/100 - s) ^ 3) (↑3 * (354/100 - t) ^ (3 - 1) * -1) t :=
    hus.pow 3
  have hw2 : HasDerivAt (fun s : ℝ => (454/100 - s) ^ 2) (↑2 * (454/100 - t) ^ (2 - 1) * -1) t :=
    hws.pow 2
  have hw3 : HasDerivAt (fun s : ℝ => (454/100 - s) ^ 3) (↑3 * (454/100 - t) ^ (3 - 1) * -1) t :=
    hws.pow 3
  have hw4 : HasDerivAt (fun s : ℝ => (454/100 - s) ^ 4) (↑4 * (454/100 - t) ^ (4 - 1) * -1) t :=
    hws.pow 4
  have hP1 := hu3.mul hws
  have hP2 := (hus.pow 2).mul hw2
  have hP3 := hus.mul hw3
  have hg1 := (hasDerivAt_const t (-2 : ℝ)).div hP1 (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have hg2 := (hasDerivAt_const t (-3 : ℝ)).div hP2 (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have hg3 := (hasDerivAt_const t (-6 : ℝ)).div hP3 (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have hg4 := (hlogu.const_mul 6).div hw4 (pow_ne_zero 4 hw')
  have hD := (((hg1.add hg2).add hg3).add hg4).const_mul (454/100)
  have hmain := ((hA.add hB).add hC).add hD
  have pA : (354 - t * 100 : ℝ) ≠ 0 := by
    have e : (354 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((354/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hu'
  have pB : (454 - t * 100 : ℝ) ≠ 0 := by
    have e : (454 - t * 100 : ℝ) = (100:ℝ) ^ 1 * ((454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hw'
  have pA2 : (125316 - t * 70800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (125316 - t * 70800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((354/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')
  have pB2 : (206116 - t * 90800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (206116 - t * 90800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')
  have pB3 : (93576664 - t * 61834800 + t ^ 2 * 13620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (93576664 - t * 61834800 + t ^ 2 * 13620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((454/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw')
  have pB4 : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((454/100 - t) ^ 4) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hw')
  have pAB : (160716 - t * 80800 + t ^ 2 * 10000 : ℝ) ≠ 0 := by
    have e : (160716 - t * 80800 + t ^ 2 * 10000 : ℝ) = (100:ℝ) ^ 2 * ((354/100 - t) * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' hw')
  have pAB2 : (72965064 - t * 52754800 + t ^ 2 * 12620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (72965064 - t * 52754800 + t ^ 2 * 12620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((354/100 - t) * (454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 2 hw'))
  have pA2B : (56893464 - t * 44674800 + t ^ 2 * 11620000 - t ^ 3 * 1000000 : ℝ) ≠ 0 := by
    have e : (56893464 - t * 44674800 + t ^ 2 * 11620000 - t ^ 3 * 1000000 : ℝ) = (100:ℝ) ^ 3 * ((354/100 - t) ^ 2 * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') hw')
  have pA3B : (20140286256 - t * 21504225600 + t ^ 2 * 8580960000 - t ^ 3 * 1516000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (20140286256 - t * 21504225600 + t ^ 2 * 8580960000 - t ^ 3 * 1516000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) ^ 3 * (454/100 - t)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hu') hw')
  have pA2B2 : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) ^ 2 * (454/100 - t) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 hw'))
  have pAB3 : (33126139056 - t * 31247185600 + t ^ 2 * 11004960000 - t ^ 3 * 1716000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (33126139056 - t * 31247185600 + t ^ 2 * 11004960000 - t ^ 3 * 1716000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * ((354/100 - t) * (454/100 - t) ^ 3) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu' (pow_ne_zero 3 hw'))
  have pABsq : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (25829632656 - t * 25971705600 + t ^ 2 * 9742960000 - t ^ 3 * 1616000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((354/100 - t) * (454/100 - t)) ^ 2) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hu' hw'))
  have pB2sq : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) ≠ 0 := by
    have e : (42483805456 - t * 37430665600 + t ^ 2 * 12366960000 - t ^ 3 * 1816000000 + t ^ 4 * 100000000 : ℝ) = (100:ℝ) ^ 4 * (((454/100 - t) ^ 2) ^ 2) := by ring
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

/-- The reduced kernel: on the whole panel `tableKernel 0` is `Fl / (5 t)`. -/
private theorem tableKernel_zero_eq {t : ℝ} (ht : t ∈ Icc (12/5) (5/2)) :
    tableKernel 0 t = (log (1024 / (22972653/781250)) * sigma0 t + 4 * log (t + 1) -
      2 * log (354/100 - t) + (454/100) * (log (354/100 - t) / (454/100 - t)) -
      log (1038312/125000)) / (5 * t) := by
  have ht1 : (0 : ℝ) < t := by linarith [ht.1]
  have hu : (0 : ℝ) < 354/100 - t := by linarith [ht.2]
  have hw : (0 : ℝ) < 454/100 - t := by linarith [ht.2]
  have h1p : (0 : ℝ) < t + 1 := by linarith [ht.1]
  have hind0 : ∀ a b : ℝ, (b < 12/5 ∨ 5/2 < a) → ind a b t = 0 := by
    intro a b h
    simp only [ind]
    rw [if_neg]
    intro hab
    rcases h with h | h <;> linarith [ht.1, ht.2, hab.1, hab.2]
  have hind1 : ∀ a b : ℝ, a ≤ 12/5 → 5/2 ≤ b → ind a b t = 1 := by
    intro a b ha hb
    simp only [ind]
    rw [if_pos]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : log ((t + 1) / (36/25 * (354/100 - t))) =
      log (t + 1) - log (36/25) - log (354/100 - t) := by
    rw [Real.log_div (ne_of_gt h1p) (ne_of_gt (mul_pos (by norm_num) hu)),
      Real.log_mul (by norm_num) (ne_of_gt hu)]
    ring
  have e2 : log ((t + 1) / (6/5 * (354/100 - t))) =
      log (t + 1) - log (6/5) - log (354/100 - t) := by
    rw [Real.log_div (ne_of_gt h1p) (ne_of_gt (mul_pos (by norm_num) hu)),
      Real.log_mul (by norm_num) (ne_of_gt hu)]
    ring
  have e3 : log ((t + 1) ^ 2 / (4807/1000)) = 2 * log (t + 1) - log (4807/1000) := by
    rw [Real.log_div (ne_of_gt (pow_pos h1p 2)) (by norm_num), Real.log_pow]
    norm_num
  have e4 : log (36/25) + log (6/5) + log (4807/1000) = log (129789/15625) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hi1 : ind (127/50) 3 t = 0 := hind0 _ _ (Or.inr (by linarith [ht.2]))
  have hi2 : ind (3807/2900) (153/100) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi3 : ind (2561/1525) (127/50) t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hi4 : ind (406/275) (127/50) t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hi5 : ind (153/100) (127/50) t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hi6 : ind (750008/538325) (2561/1525) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi7 : ind (2561/1525) (864189/511850) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi8 : ind (2043/1450) (864189/511850) t = 0 := hind0 _ _ (Or.inl (by linarith [ht.1]))
  have hi9 : ind (864189/511850) (127/50) t = 1 := hind1 _ _ (by linarith [ht.1]) (by linarith [ht.2])
  unfold tableKernel
  rw [dif_pos (by norm_num : (0 : Fin 9).val < 4)]
  simp only [Xi2, tableParams, alpha]
  norm_num
  rw [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9]
  have hc1r : (177/50 : ℝ) = 354/100 := by norm_num
  rw [hc1r, e1, e2, e3, ← e4]
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht1
  have hw' : (454/100 - t : ℝ) ≠ 0 := ne_of_gt hw
  have hq0 : (1 - t / (227/50) : ℝ) ≠ 0 := by
    have hlt : t / (227/50) < 1 := by
      rw [div_lt_one (by norm_num : (0:ℝ) < 227/50)]
      linarith [ht.2]
    intro h
    linarith
  field_simp [ht0, hw', hq0]
  ring

/-- `X` coefficient of half `1`: a lower bound for `Fl` at the midpoint `97/40`. -/
private theorem ker_X_1 : (3.26029858666497149 : ℝ) ≤
    log (1024 / (22972653/781250)) * sigma0 (97/40) + 4 * log (97/40 + 1) -
      2 * log (354/100 - 97/40) + (454/100) * (log (354/100 - 97/40) / (454/100 - 97/40)) -
      log (1038312/125000) := by
  have hs := sig0_lo_1
  have hc := log_c_bounds
  have hA := log_137_40_bounds
  have hM := log_223_200_bounds
  have hd := log_const_bounds
  rw [show (354/100 - 97/40 : ℝ) = (223/200) by norm_num,
      show (454/100 - 97/40 : ℝ) = (423/200) by norm_num,
      show ((97/40 : ℝ) + 1) = (137/40) by norm_num]
  have hT1 : (3.55030721911035594 * 0.123081050004061376 : ℝ) ≤
      log (1024 / (22972653/781250)) * sigma0 (97/40) := by
    have s1 : (3.55030721911035594 : ℝ) * sigma0 (97/40) ≤ log (1024 / (22972653/781250)) * sigma0 (97/40) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.123081050004061376) hs)
    have s2 : (3.55030721911035594 : ℝ) * (0.123081050004061376 : ℝ) ≤ (3.55030721911035594 : ℝ) * sigma0 (97/40) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.23110147160850773 : ℝ) ≤ 4 * log ((137/40) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.108854404912082149 : ℝ) ≤ -2 * log ((223/200) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.108854404912082075 : ℝ) / ((423/200) : ℝ) ≤ log ((223/200) : ℝ) / ((423/200) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (454/100) * (0.108854404912082075 / ((423/200) : ℝ)) ≤ (454/100) * (log ((223/200) : ℝ) / ((423/200) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 454/100)
  have hT5 : -(2.1170378592938516 : ℝ) ≤ -log (1038312/125000) := by nlinarith [hd.1]
  have hnum : (3.26029858666497149 : ℝ) ≤ 3.55030721911035594 * 0.123081050004061376 + 4 * 1.23110147160850773 + -2 * 0.108854404912082149 +
      (454/100) * (0.108854404912082075 / (423/200)) + -2.1170378592938516 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of half `1`: an upper bound for `Fl'` at the midpoint `97/40`. -/
private theorem ker_B_1 :
    log (1024 / (22972653/781250)) * (log ((97/40 + 2) / 3) / (97/40 + 1)) / (1 - sigma 3 5 4) +
        4 / (97/40 + 1) + 2 / (354/100 - 97/40) +
        (454/100) * (-1 / ((354/100 - 97/40) * (454/100 - 97/40)) +
          log (354/100 - 97/40) / (454/100 - 97/40) ^ 2) ≤ (1.63329464104997761 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_59_40_bounds
  have hM := log_223_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show ((97/40 : ℝ) + 1) = (137/40) by norm_num,
      show (((97/40 : ℝ) + 2) / 3) = (59/40 : ℝ) by norm_num,
      show (354/100 - 97/40 : ℝ) = (223/200) by norm_num,
      show (454/100 - 97/40 : ℝ) = (423/200) by norm_num]
  have hXpos : (0 : ℝ) ≤ log (59/40 : ℝ) / ((137/40) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (22972653/781250)) * (log (59/40 : ℝ) / ((137/40) : ℝ)) ≤
      (3.55030721916035595 : ℝ) * (0.388657989803618766 / ((137/40) : ℝ)) := by
    have a1 : log (1024 / (22972653/781250)) * (log (59/40 : ℝ) / ((137/40) : ℝ)) ≤
        (3.55030721916035595 : ℝ) * (log (59/40 : ℝ) / ((137/40) : ℝ)) := mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.55030721916035595 : ℝ) * (log (59/40 : ℝ) / ((137/40) : ℝ)) ≤
        (3.55030721916035595 : ℝ) * (0.388657989803618766 / ((137/40) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (22972653/781250)) * (log (59/40 : ℝ) / ((137/40) : ℝ)) /
        (1 - sigma 3 5 4) ≤ (3.55030721916035595 : ℝ) * (0.388657989803618766 / ((137/40) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (22972653/781250)) * (log (59/40 : ℝ) / ((137/40) : ℝ)) /
          (1 - sigma 3 5 4) ≤ (3.55030721916035595 : ℝ) * (0.388657989803618766 / ((137/40) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.55030721916035595 : ℝ) * (0.388657989803618766 / ((137/40) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.55030721916035595 : ℝ) * (0.388657989803618766 / ((137/40) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (454/100) * (-1 / (((223/200) : ℝ) * ((423/200) : ℝ)) + log ((223/200) : ℝ) / ((423/200) : ℝ) ^ 2) ≤
      (454/100) * (-1 / (((223/200) : ℝ) * ((423/200) : ℝ)) + (0.108854404912082149 : ℝ) / ((423/200) : ℝ) ^ 2) := by
    have s : log ((223/200) : ℝ) / ((423/200) : ℝ) ^ 2 ≤ (0.108854404912082149 : ℝ) / ((423/200) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    have t2 : (454/100) * (-1 / (((223/200) : ℝ) * ((423/200) : ℝ)) + log ((223/200) : ℝ) / ((423/200) : ℝ) ^ 2) ≤
        (454/100) * (-1 / (((223/200) : ℝ) * ((423/200) : ℝ)) + (0.108854404912082149 : ℝ) / ((423/200) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 454/100)
    exact t2
  have hnum : (3.55030721916035595 : ℝ) * (0.388657989803618766 / ((137/40) : ℝ)) / (0.828306575 : ℝ) + 4 / ((137/40) : ℝ) + 2 / ((223/200) : ℝ) +
      (454/100) * (-1 / (((223/200) : ℝ) * ((423/200) : ℝ)) + (0.108854404912082149 : ℝ) / ((423/200) : ℝ) ^ 2) ≤ (1.63329464104997761 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of half `1`: a lower bound for `Fl''/2` at the midpoint `97/40`. -/
private theorem ker_C_1 : (-1.01705356855037754 : ℝ) ≤
    (log (1024 / (22972653/781250)) *
          ((1 / (97/40 + 2) * (97/40 + 1) - log ((97/40 + 2) / 3)) / (97/40 + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / (97/40 + 1) ^ 2 + 2 / (354/100 - 97/40) ^ 2 +
        (454/100) * (-1 / ((354/100 - 97/40) ^ 2 * (454/100 - 97/40)) -
          2 / ((354/100 - 97/40) * (454/100 - 97/40) ^ 2) +
          2 * log (354/100 - 97/40) / (454/100 - 97/40) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_59_40_bounds
  have hM := log_223_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((97/40 : ℝ) + 2) / 3) = (59/40 : ℝ) by norm_num,
      show ((97/40 : ℝ) + 1) = (137/40) by norm_num,
      show ((97/40 : ℝ) + 2) = (177/40) by norm_num,
      show (354/100 - 97/40 : ℝ) = (223/200) by norm_num,
      show (454/100 - 97/40 : ℝ) = (423/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (22972653/781250)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.55030721911035594) hc.1) hK.le
  have hcKge : (3.55030721911035594 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (22972653/781250)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.55030721911035594) hc.1)
  have hS2pos : (0 : ℝ) ≤ ((1 / (177/40) * (137/40) - (0.388657989803618766 : ℝ)) / ((137/40) : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ 1 / (177/40) * (137/40) - (0.388657989803618766 : ℝ) := by
      have e : (1 / (177/40) * (137/40) : ℝ) = (137/40) / (177/40) := by ring
      rw [e]
      have hq : ((137/40) : ℝ) / (177/40) = ((137/177) : ℝ) := by norm_num
      rw [hq]
      linarith
    exact div_nonneg h (by norm_num)
  have hS2 : ((1 / (177/40) * (137/40) - (0.388657989803618766 : ℝ)) / ((137/40) : ℝ) ^ 2) ≤
      ((1 / (177/40) * (137/40) - log (59/40 : ℝ)) / ((137/40) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hT1 : (3.55030721911035594 : ℝ) / (0.828306585 : ℝ) * ((1 / (177/40) * (137/40) - (0.388657989803618766 : ℝ)) / ((137/40) : ℝ) ^ 2) ≤
      log (1024 / (22972653/781250)) *
        ((1 / (177/40) * (137/40) - log (59/40 : ℝ)) / ((137/40) : ℝ) ^ 2) / (1 - sigma 3 5 4) := by
    have e : log (1024 / (22972653/781250)) *
          ((1 / (177/40) * (137/40) - log (59/40 : ℝ)) / ((137/40) : ℝ) ^ 2) / (1 - sigma 3 5 4) =
        (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
          ((1 / (177/40) * (137/40) - log (59/40 : ℝ)) / ((137/40) : ℝ) ^ 2) := by ring
    rw [e]
    calc (3.55030721911035594 : ℝ) / (0.828306585 : ℝ) * ((1 / (177/40) * (137/40) - (0.388657989803618766 : ℝ)) / ((137/40) : ℝ) ^ 2)
        ≤ (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
            ((1 / (177/40) * (137/40) - (0.388657989803618766 : ℝ)) / ((137/40) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcKge hS2pos
      _ ≤ (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
            ((1 / (177/40) * (137/40) - log (59/40 : ℝ)) / ((137/40) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hcKpos
  have hs2 : 2 * (0.108854404912082075 : ℝ) / ((423/200) : ℝ) ^ 3 ≤ 2 * log ((223/200) : ℝ) / ((423/200) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.1]
  have hT2 : (454/100) * (-1 / (((223/200) : ℝ) ^ 2 * ((423/200) : ℝ)) -
        2 / (((223/200) : ℝ) * ((423/200) : ℝ) ^ 2) + 2 * (0.108854404912082075 : ℝ) / ((423/200) : ℝ) ^ 3) ≤
      (454/100) * (-1 / (((223/200) : ℝ) ^ 2 * ((423/200) : ℝ)) -
        2 / (((223/200) : ℝ) * ((423/200) : ℝ) ^ 2) + 2 * log ((223/200) : ℝ) / ((423/200) : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hs2]) (by norm_num : (0 : ℝ) ≤ 454/100)
  have hnum : (-1.01705356855037754 : ℝ) ≤ ((3.55030721911035594 : ℝ) / (0.828306585 : ℝ) *
        ((1 / (177/40) * (137/40) - (0.388657989803618766 : ℝ)) / ((137/40) : ℝ) ^ 2) - 4 / ((137/40) : ℝ) ^ 2 + 2 / ((223/200) : ℝ) ^ 2 +
        (454/100) * (-1 / (((223/200) : ℝ) ^ 2 * ((423/200) : ℝ)) - 2 / (((223/200) : ℝ) * ((423/200) : ℝ) ^ 2) +
          2 * (0.108854404912082075 : ℝ) / ((423/200) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hT2, hnum]

/-- `D` coefficient of half `1`: `Fl'''` at the midpoint `97/40`, halved... the third Taylor
coefficient is negative, which is all the panel bound needs. -/
private theorem ker_D_1 :
    (log (1024 / (22972653/781250)) *
          (1 / ((97/40 + 2) ^ 2 * (97/40 + 1) ^ 2) - 3 / ((97/40 + 2) * (97/40 + 1) ^ 2) +
            2 * log ((97/40 + 2) / 3) / (97/40 + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (97/40 + 1) ^ 3 + 4 / (354/100 - 97/40) ^ 3 +
        (454/100) * (-2 / ((354/100 - 97/40) ^ 3 * (454/100 - 97/40)) -
          3 / ((354/100 - 97/40) ^ 2 * (454/100 - 97/40) ^ 2) -
          6 / ((354/100 - 97/40) * (454/100 - 97/40) ^ 3) +
          6 * log (354/100 - 97/40) / (454/100 - 97/40) ^ 4)) / 6 ≤ 0 := by
  have hc := log_c_bounds
  have hL := log_59_40_bounds
  have hM := log_223_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  rw [show (((97/40 : ℝ) + 2) / 3) = (59/40 : ℝ) by norm_num,
      show ((97/40 : ℝ) + 1) = (137/40) by norm_num,
      show ((97/40 : ℝ) + 2) = (177/40) by norm_num,
      show (354/100 - 97/40 : ℝ) = (223/200) by norm_num,
      show (454/100 - 97/40 : ℝ) = (423/200) by norm_num]
  have hc0pos : (0 : ℝ) ≤ log (1024 / (22972653/781250)) := by linarith [hc.1]
  have hnum3 : (1 / (((177/40) : ℝ) ^ 2 * (137/40) ^ 2) - 3 / (((177/40) : ℝ) * (137/40) ^ 2) +
      2 * log (59/40 : ℝ) / ((137/40) : ℝ) ^ 3) ≤ 0 := by
    have h1 : 2 * log (59/40 : ℝ) / ((137/40) : ℝ) ^ 3 ≤ 2 * (0.388657989803618766 : ℝ) / ((137/40) : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith [hL.2]
    have h2 : 1 / (((177/40) : ℝ) ^ 2 * (137/40) ^ 2) - 3 / (((177/40) : ℝ) * (137/40) ^ 2) +
        2 * (0.388657989803618766 : ℝ) / ((137/40) : ℝ) ^ 3 ≤ 0 := by norm_num
    linarith [h1, h2]
  have hsig3 : log (1024 / (22972653/781250)) *
        (1 / (((177/40) : ℝ) ^ 2 * (137/40) ^ 2) - 3 / (((177/40) : ℝ) * (137/40) ^ 2) +
          2 * log (59/40 : ℝ) / ((137/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤ 0 := by
    have e : log (1024 / (22972653/781250)) *
          (1 / (((177/40) : ℝ) ^ 2 * (137/40) ^ 2) - 3 / (((177/40) : ℝ) * (137/40) ^ 2) +
            2 * log (59/40 : ℝ) / ((137/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) =
        (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
          (1 / (((177/40) : ℝ) ^ 2 * (137/40) ^ 2) - 3 / (((177/40) : ℝ) * (137/40) ^ 2) +
            2 * log (59/40 : ℝ) / ((137/40) : ℝ) ^ 3) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc0pos hK.le) hnum3
  have h8 : 8 / ((137/40) : ℝ) ^ 3 ≤ 0.21 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have h4 : 4 / ((223/200) : ℝ) ^ 3 ≤ 3.56 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA1 : -2 / (((223/200) : ℝ) ^ 3 * ((423/200) : ℝ)) ≤ -0.63 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA2 : -3 / (((223/200) : ℝ) ^ 2 * ((423/200) : ℝ) ^ 2) ≤ -0.5 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA3 : -6 / (((223/200) : ℝ) * ((423/200) : ℝ) ^ 3) ≤ -0.53 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA4 : 6 * log ((223/200) : ℝ) / ((423/200) : ℝ) ^ 4 ≤ 0.038 := by
    have hpos : (0 : ℝ) < ((423/200) : ℝ) ^ 4 := by norm_num
    rw [div_le_iff₀ hpos]
    nlinarith [hM.2]
  have hA : (454/100) * (-2 / (((223/200) : ℝ) ^ 3 * ((423/200) : ℝ)) -
        3 / (((223/200) : ℝ) ^ 2 * ((423/200) : ℝ) ^ 2) -
        6 / (((223/200) : ℝ) * ((423/200) : ℝ) ^ 3) +
        6 * log ((223/200) : ℝ) / ((423/200) : ℝ) ^ 4) ≤ (454/100 : ℝ) * (-1.66 : ℝ) := by
    nlinarith [hA1, hA2, hA3, hA4]
  have hnum : ((3.55030721911035594 : ℝ) / 1 +
        8 / ((137/40) : ℝ) ^ 3 + 4 / ((223/200) : ℝ) ^ 3) + (454/100 : ℝ) * (-1.66 : ℝ) ≤ 0 := by
    norm_num
  linarith [hsig3, h8, h4, hA, hnum]

/-- `X` coefficient of half `2`: a lower bound for `Fl` at the midpoint `99/40`. -/
private theorem ker_X_2 : (3.33931140119558778 : ℝ) ≤
    log (1024 / (22972653/781250)) * sigma0 (99/40) + 4 * log (99/40 + 1) -
      2 * log (354/100 - 99/40) + (454/100) * (log (354/100 - 99/40) / (454/100 - 99/40)) -
      log (1038312/125000) := by
  have hs := sig0_lo_2
  have hc := log_c_bounds
  have hA := log_139_40_bounds
  have hM := log_213_200_bounds
  have hd := log_const_bounds
  rw [show (354/100 - 99/40 : ℝ) = (213/200) by norm_num,
      show (454/100 - 99/40 : ℝ) = (413/200) by norm_num,
      show ((99/40 : ℝ) + 1) = (139/40) by norm_num]
  have hT1 : (3.55030721911035594 * 0.129979701742700578 : ℝ) ≤
      log (1024 / (22972653/781250)) * sigma0 (99/40) := by
    have s1 : (3.55030721911035594 : ℝ) * sigma0 (99/40) ≤ log (1024 / (22972653/781250)) * sigma0 (99/40) :=
      mul_le_mul_of_nonneg_right hc.1 (le_trans (by norm_num : (0 : ℝ) ≤ 0.129979701742700578) hs)
    have s2 : (3.55030721911035594 : ℝ) * (0.129979701742700578 : ℝ) ≤ (3.55030721911035594 : ℝ) * sigma0 (99/40) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  have hT2 : 4 * (1.24559447900864548 : ℝ) ≤ 4 * log ((139/40) : ℝ) := by nlinarith [hA.1]
  have hT3 : -2 * (0.0629747991613884354 : ℝ) ≤ -2 * log ((213/200) : ℝ) := by nlinarith [hM.2]
  have hd1 : (0.0629747991613884352 : ℝ) / ((413/200) : ℝ) ≤ log ((213/200) : ℝ) / ((413/200) : ℝ) :=
    div_le_div_of_nonneg_right hM.1 (by norm_num)
  have hT4 : (454/100) * (0.0629747991613884352 / ((413/200) : ℝ)) ≤ (454/100) * (log ((213/200) : ℝ) / ((413/200) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 454/100)
  have hT5 : -(2.1170378592938516 : ℝ) ≤ -log (1038312/125000) := by nlinarith [hd.1]
  have hnum : (3.33931140119558778 : ℝ) ≤ 3.55030721911035594 * 0.129979701742700578 + 4 * 1.24559447900864548 + -2 * 0.0629747991613884354 +
      (454/100) * (0.0629747991613884352 / (413/200)) + -2.1170378592938516 := by norm_num
  linarith [hT1, hT2, hT3, hT4, hT5, hnum]

/-- `B` coefficient of half `2`: an upper bound for `Fl'` at the midpoint `99/40`. -/
private theorem ker_B_2 :
    log (1024 / (22972653/781250)) * (log ((99/40 + 2) / 3) / (99/40 + 1)) / (1 - sigma 3 5 4) +
        4 / (99/40 + 1) + 2 / (354/100 - 99/40) +
        (454/100) * (-1 / ((354/100 - 99/40) * (454/100 - 99/40)) +
          log (354/100 - 99/40) / (454/100 - 99/40) ^ 2) ≤ (1.52494491032290904 : ℝ) := by
  have hc := log_c_bounds
  have hL := log_179_120_bounds
  have hM := log_213_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKlo : (0.828306575 : ℝ) ≤ (1 : ℝ) - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  rw [show ((99/40 : ℝ) + 1) = (139/40) by norm_num,
      show (((99/40 : ℝ) + 2) / 3) = (179/120 : ℝ) by norm_num,
      show (354/100 - 99/40 : ℝ) = (213/200) by norm_num,
      show (454/100 - 99/40 : ℝ) = (413/200) by norm_num]
  have hXpos : (0 : ℝ) ≤ log (179/120 : ℝ) / ((139/40) : ℝ) :=
    div_nonneg (le_trans (by norm_num) hL.1) (by norm_num)
  have hnum1 : log (1024 / (22972653/781250)) * (log (179/120 : ℝ) / ((139/40) : ℝ)) ≤
      (3.55030721916035595 : ℝ) * (0.399894063070544621 / ((139/40) : ℝ)) := by
    have a1 : log (1024 / (22972653/781250)) * (log (179/120 : ℝ) / ((139/40) : ℝ)) ≤
        (3.55030721916035595 : ℝ) * (log (179/120 : ℝ) / ((139/40) : ℝ)) := mul_le_mul_of_nonneg_right hc.2 hXpos
    have a2 : (3.55030721916035595 : ℝ) * (log (179/120 : ℝ) / ((139/40) : ℝ)) ≤
        (3.55030721916035595 : ℝ) * (0.399894063070544621 / ((139/40) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL.2 (by norm_num)) (by norm_num)
    linarith [a1, a2]
  have hT1 : log (1024 / (22972653/781250)) * (log (179/120 : ℝ) / ((139/40) : ℝ)) /
        (1 - sigma 3 5 4) ≤ (3.55030721916035595 : ℝ) * (0.399894063070544621 / ((139/40) : ℝ)) / (0.828306575 : ℝ) := by
    have h1 : log (1024 / (22972653/781250)) * (log (179/120 : ℝ) / ((139/40) : ℝ)) /
          (1 - sigma 3 5 4) ≤ (3.55030721916035595 : ℝ) * (0.399894063070544621 / ((139/40) : ℝ)) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right hnum1 hK.le
    have h2 : (3.55030721916035595 : ℝ) * (0.399894063070544621 / ((139/40) : ℝ)) / (1 - sigma 3 5 4) ≤
        (3.55030721916035595 : ℝ) * (0.399894063070544621 / ((139/40) : ℝ)) / (0.828306575 : ℝ) := by
      rw [div_le_div_iff₀ hK (by norm_num)]
      exact mul_le_mul_of_nonneg_left hKlo (by norm_num)
    exact le_trans h1 h2
  have hT2 : (454/100) * (-1 / (((213/200) : ℝ) * ((413/200) : ℝ)) + log ((213/200) : ℝ) / ((413/200) : ℝ) ^ 2) ≤
      (454/100) * (-1 / (((213/200) : ℝ) * ((413/200) : ℝ)) + (0.0629747991613884354 : ℝ) / ((413/200) : ℝ) ^ 2) := by
    have s : log ((213/200) : ℝ) / ((413/200) : ℝ) ^ 2 ≤ (0.0629747991613884354 : ℝ) / ((413/200) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM.2 (by norm_num)
    have t2 : (454/100) * (-1 / (((213/200) : ℝ) * ((413/200) : ℝ)) + log ((213/200) : ℝ) / ((413/200) : ℝ) ^ 2) ≤
        (454/100) * (-1 / (((213/200) : ℝ) * ((413/200) : ℝ)) + (0.0629747991613884354 : ℝ) / ((413/200) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [s]) (by norm_num : (0 : ℝ) ≤ 454/100)
    exact t2
  have hnum : (3.55030721916035595 : ℝ) * (0.399894063070544621 / ((139/40) : ℝ)) / (0.828306575 : ℝ) + 4 / ((139/40) : ℝ) + 2 / ((213/200) : ℝ) +
      (454/100) * (-1 / (((213/200) : ℝ) * ((413/200) : ℝ)) + (0.0629747991613884354 : ℝ) / ((413/200) : ℝ) ^ 2) ≤ (1.52494491032290904 : ℝ) := by
    norm_num
  linarith [hT1, hT2, hnum]

/-- `C` coefficient of half `2`: a lower bound for `Fl''/2` at the midpoint `99/40`. -/
private theorem ker_C_2 : (-1.15352740497694108 : ℝ) ≤
    (log (1024 / (22972653/781250)) *
          ((1 / (99/40 + 2) * (99/40 + 1) - log ((99/40 + 2) / 3)) / (99/40 + 1) ^ 2) /
          (1 - sigma 3 5 4) -
        4 / (99/40 + 1) ^ 2 + 2 / (354/100 - 99/40) ^ 2 +
        (454/100) * (-1 / ((354/100 - 99/40) ^ 2 * (454/100 - 99/40)) -
          2 / ((354/100 - 99/40) * (454/100 - 99/40) ^ 2) +
          2 * log (354/100 - 99/40) / (454/100 - 99/40) ^ 3)) / 2 := by
  have hc := log_c_bounds
  have hL := log_179_120_bounds
  have hM := log_213_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  rw [show (((99/40 : ℝ) + 2) / 3) = (179/120 : ℝ) by norm_num,
      show ((99/40 : ℝ) + 1) = (139/40) by norm_num,
      show ((99/40 : ℝ) + 2) = (179/40) by norm_num,
      show (354/100 - 99/40 : ℝ) = (213/200) by norm_num,
      show (454/100 - 99/40 : ℝ) = (413/200) by norm_num]
  have hcKpos : (0 : ℝ) ≤ log (1024 / (22972653/781250)) / (1 - sigma 3 5 4) :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3.55030721911035594) hc.1) hK.le
  have hcKge : (3.55030721911035594 : ℝ) / (0.828306585 : ℝ) ≤
      log (1024 / (22972653/781250)) / (1 - sigma 3 5 4) := by
    rw [div_le_div_iff₀ (by norm_num) hK]
    exact mul_le_mul hc.1 hKhi (le_of_lt hK) (le_trans (by norm_num : (0 : ℝ) ≤ 3.55030721911035594) hc.1)
  have hS2pos : (0 : ℝ) ≤ ((1 / (179/40) * (139/40) - (0.399894063070544621 : ℝ)) / ((139/40) : ℝ) ^ 2) := by
    have h : (0 : ℝ) ≤ 1 / (179/40) * (139/40) - (0.399894063070544621 : ℝ) := by
      have e : (1 / (179/40) * (139/40) : ℝ) = (139/40) / (179/40) := by ring
      rw [e]
      have hq : ((139/40) : ℝ) / (179/40) = ((139/179) : ℝ) := by norm_num
      rw [hq]
      linarith
    exact div_nonneg h (by norm_num)
  have hS2 : ((1 / (179/40) * (139/40) - (0.399894063070544621 : ℝ)) / ((139/40) : ℝ) ^ 2) ≤
      ((1 / (179/40) * (139/40) - log (179/120 : ℝ)) / ((139/40) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hL.2]
  have hT1 : (3.55030721911035594 : ℝ) / (0.828306585 : ℝ) * ((1 / (179/40) * (139/40) - (0.399894063070544621 : ℝ)) / ((139/40) : ℝ) ^ 2) ≤
      log (1024 / (22972653/781250)) *
        ((1 / (179/40) * (139/40) - log (179/120 : ℝ)) / ((139/40) : ℝ) ^ 2) / (1 - sigma 3 5 4) := by
    have e : log (1024 / (22972653/781250)) *
          ((1 / (179/40) * (139/40) - log (179/120 : ℝ)) / ((139/40) : ℝ) ^ 2) / (1 - sigma 3 5 4) =
        (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
          ((1 / (179/40) * (139/40) - log (179/120 : ℝ)) / ((139/40) : ℝ) ^ 2) := by ring
    rw [e]
    calc (3.55030721911035594 : ℝ) / (0.828306585 : ℝ) * ((1 / (179/40) * (139/40) - (0.399894063070544621 : ℝ)) / ((139/40) : ℝ) ^ 2)
        ≤ (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
            ((1 / (179/40) * (139/40) - (0.399894063070544621 : ℝ)) / ((139/40) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcKge hS2pos
      _ ≤ (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
            ((1 / (179/40) * (139/40) - log (179/120 : ℝ)) / ((139/40) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hcKpos
  have hs2 : 2 * (0.0629747991613884352 : ℝ) / ((413/200) : ℝ) ^ 3 ≤ 2 * log ((213/200) : ℝ) / ((413/200) : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [hM.1]
  have hT2 : (454/100) * (-1 / (((213/200) : ℝ) ^ 2 * ((413/200) : ℝ)) -
        2 / (((213/200) : ℝ) * ((413/200) : ℝ) ^ 2) + 2 * (0.0629747991613884352 : ℝ) / ((413/200) : ℝ) ^ 3) ≤
      (454/100) * (-1 / (((213/200) : ℝ) ^ 2 * ((413/200) : ℝ)) -
        2 / (((213/200) : ℝ) * ((413/200) : ℝ) ^ 2) + 2 * log ((213/200) : ℝ) / ((413/200) : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hs2]) (by norm_num : (0 : ℝ) ≤ 454/100)
  have hnum : (-1.15352740497694108 : ℝ) ≤ ((3.55030721911035594 : ℝ) / (0.828306585 : ℝ) *
        ((1 / (179/40) * (139/40) - (0.399894063070544621 : ℝ)) / ((139/40) : ℝ) ^ 2) - 4 / ((139/40) : ℝ) ^ 2 + 2 / ((213/200) : ℝ) ^ 2 +
        (454/100) * (-1 / (((213/200) : ℝ) ^ 2 * ((413/200) : ℝ)) - 2 / (((213/200) : ℝ) * ((413/200) : ℝ) ^ 2) +
          2 * (0.0629747991613884352 : ℝ) / ((413/200) : ℝ) ^ 3)) / 2 := by norm_num
  linarith [hT1, hT2, hnum]

/-- `D` coefficient of half `2`: `Fl'''` at the midpoint `99/40`, halved... the third Taylor
coefficient is negative, which is all the panel bound needs. -/
private theorem ker_D_2 :
    (log (1024 / (22972653/781250)) *
          (1 / ((99/40 + 2) ^ 2 * (99/40 + 1) ^ 2) - 3 / ((99/40 + 2) * (99/40 + 1) ^ 2) +
            2 * log ((99/40 + 2) / 3) / (99/40 + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (99/40 + 1) ^ 3 + 4 / (354/100 - 99/40) ^ 3 +
        (454/100) * (-2 / ((354/100 - 99/40) ^ 3 * (454/100 - 99/40)) -
          3 / ((354/100 - 99/40) ^ 2 * (454/100 - 99/40) ^ 2) -
          6 / ((354/100 - 99/40) * (454/100 - 99/40) ^ 3) +
          6 * log (354/100 - 99/40) / (454/100 - 99/40) ^ 4)) / 6 ≤ 0 := by
  have hc := log_c_bounds
  have hL := log_179_120_bounds
  have hM := log_213_200_bounds
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  rw [show (((99/40 : ℝ) + 2) / 3) = (179/120 : ℝ) by norm_num,
      show ((99/40 : ℝ) + 1) = (139/40) by norm_num,
      show ((99/40 : ℝ) + 2) = (179/40) by norm_num,
      show (354/100 - 99/40 : ℝ) = (213/200) by norm_num,
      show (454/100 - 99/40 : ℝ) = (413/200) by norm_num]
  have hc0pos : (0 : ℝ) ≤ log (1024 / (22972653/781250)) := by linarith [hc.1]
  have hnum3 : (1 / (((179/40) : ℝ) ^ 2 * (139/40) ^ 2) - 3 / (((179/40) : ℝ) * (139/40) ^ 2) +
      2 * log (179/120 : ℝ) / ((139/40) : ℝ) ^ 3) ≤ 0 := by
    have h1 : 2 * log (179/120 : ℝ) / ((139/40) : ℝ) ^ 3 ≤ 2 * (0.399894063070544621 : ℝ) / ((139/40) : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith [hL.2]
    have h2 : 1 / (((179/40) : ℝ) ^ 2 * (139/40) ^ 2) - 3 / (((179/40) : ℝ) * (139/40) ^ 2) +
        2 * (0.399894063070544621 : ℝ) / ((139/40) : ℝ) ^ 3 ≤ 0 := by norm_num
    linarith [h1, h2]
  have hsig3 : log (1024 / (22972653/781250)) *
        (1 / (((179/40) : ℝ) ^ 2 * (139/40) ^ 2) - 3 / (((179/40) : ℝ) * (139/40) ^ 2) +
          2 * log (179/120 : ℝ) / ((139/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) ≤ 0 := by
    have e : log (1024 / (22972653/781250)) *
          (1 / (((179/40) : ℝ) ^ 2 * (139/40) ^ 2) - 3 / (((179/40) : ℝ) * (139/40) ^ 2) +
            2 * log (179/120 : ℝ) / ((139/40) : ℝ) ^ 3) / (1 - sigma 3 5 4) =
        (log (1024 / (22972653/781250)) / (1 - sigma 3 5 4)) *
          (1 / (((179/40) : ℝ) ^ 2 * (139/40) ^ 2) - 3 / (((179/40) : ℝ) * (139/40) ^ 2) +
            2 * log (179/120 : ℝ) / ((139/40) : ℝ) ^ 3) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc0pos hK.le) hnum3
  have h8 : 8 / ((139/40) : ℝ) ^ 3 ≤ 0.21 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have h4 : 4 / ((213/200) : ℝ) ^ 3 ≤ 3.56 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA1 : -2 / (((213/200) : ℝ) ^ 3 * ((413/200) : ℝ)) ≤ -0.63 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA2 : -3 / (((213/200) : ℝ) ^ 2 * ((413/200) : ℝ) ^ 2) ≤ -0.5 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA3 : -6 / (((213/200) : ℝ) * ((413/200) : ℝ) ^ 3) ≤ -0.53 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num
  have hA4 : 6 * log ((213/200) : ℝ) / ((413/200) : ℝ) ^ 4 ≤ 0.038 := by
    have hpos : (0 : ℝ) < ((413/200) : ℝ) ^ 4 := by norm_num
    rw [div_le_iff₀ hpos]
    nlinarith [hM.2]
  have hA : (454/100) * (-2 / (((213/200) : ℝ) ^ 3 * ((413/200) : ℝ)) -
        3 / (((213/200) : ℝ) ^ 2 * ((413/200) : ℝ) ^ 2) -
        6 / (((213/200) : ℝ) * ((413/200) : ℝ) ^ 3) +
        6 * log ((213/200) : ℝ) / ((413/200) : ℝ) ^ 4) ≤ (454/100 : ℝ) * (-1.66 : ℝ) := by
    nlinarith [hA1, hA2, hA3, hA4]
  have hnum : ((3.55030721911035594 : ℝ) / 1 +
        8 / ((139/40) : ℝ) ^ 3 + 4 / ((213/200) : ℝ) ^ 3) + (454/100 : ℝ) * (-1.66 : ℝ) ≤ 0 := by
    norm_num
  linarith [hsig3, h8, h4, hA, hnum]

set_option maxHeartbeats 4000000 in
/-- Lower bound for the fourth derivative of `Fl` on the whole panel.  Each summand is bounded
separately and the panel value `-300` is very generous. -/
private theorem ker_F4_lower {t : ℝ} (ht : t ∈ Icc (12/5) (5/2)) : (-300 : ℝ) ≤
    log (1024 / (22972653/781250)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
      24 / (t + 1) ^ 4 + 12 / (354/100 - t) ^ 4 +
      (454/100) * (-6 / ((354/100 - t) ^ 4 * (454/100 - t)) -
        8 / ((354/100 - t) ^ 3 * (454/100 - t) ^ 2) -
        12 / ((354/100 - t) ^ 2 * (454/100 - t) ^ 3) -
        24 / ((354/100 - t) * (454/100 - t) ^ 4) +
        24 * log (354/100 - t) / (454/100 - t) ^ 5) := by
  have h1 : (1 : ℝ) < t + 1 := by linarith [ht.1]
  have h2 : (1 : ℝ) < t + 2 := by linarith [ht.1]
  have hu : (1 : ℝ) < 354/100 - t := by linarith [ht.2]
  have hw : (1 : ℝ) < 454/100 - t := by linarith [ht.2]
  have hK : 0 < (1 : ℝ) - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : (1 : ℝ) - sigma 3 5 4 ≤ (0.828306585 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hc := log_c_bounds
  have hc0pos : (0 : ℝ) ≤ log (1024 / (22972653/781250)) := by linarith [hc.1]
  have hlog2 : log ((t + 2) / 3) ≤ (1/2 : ℝ) := by
    have hle : log ((t + 2) / 3) ≤ (t + 2) / 3 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [h2] : (0 : ℝ) < (t + 2) / 3)
    linarith [hle, ht.1, ht.2]
  have hlogpos : (0 : ℝ) ≤ log ((t + 2) / 3) := Real.log_nonneg (by linarith [ht.1])
  have hue : (0 : ℝ) ≤ log (354/100 - t) := Real.log_nonneg (le_of_lt hu)
  -- the five summands of the `sigma0''''` bracket, as opaque atoms
  set B1 := 2 / ((t + 2) ^ 3 * (t + 1) ^ 2) with hB1
  set B2 := 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) with hB2
  set B3 := 3 / ((t + 2) ^ 2 * (t + 1) ^ 2) with hB3
  set B4 := 8 / ((t + 2) * (t + 1) ^ 3) with hB4
  set B5 := 6 * log ((t + 2) / 3) / (t + 1) ^ 4 with hB5
  have q1 : (0 : ℝ) < (t + 2) ^ 3 * (t + 1) ^ 2 := mul_pos (pow_pos (by linarith : (0:ℝ) < t + 2) 3) (pow_pos (by linarith : (0:ℝ) < t + 1) 2)
  have q2 : (0 : ℝ) < (t + 2) ^ 2 * (t + 1) ^ 3 := mul_pos (pow_pos (by linarith : (0:ℝ) < t + 2) 2) (pow_pos (by linarith : (0:ℝ) < t + 1) 3)
  have q3 : (0 : ℝ) < (t + 2) ^ 2 * (t + 1) ^ 2 := mul_pos (pow_pos (by linarith : (0:ℝ) < t + 2) 2) (pow_pos (by linarith : (0:ℝ) < t + 1) 2)
  have q4 : (0 : ℝ) < (t + 2) * (t + 1) ^ 3 := mul_pos (by linarith : (0:ℝ) < t + 2) (pow_pos (by linarith : (0:ℝ) < t + 1) 3)
  have q5 : (0 : ℝ) < (t + 1) ^ 4 := pow_pos (by linarith : (0:ℝ) < t + 1) 4
  have p5 : (0 : ℝ) < (354/100 - t) ^ 4 * (454/100 - t) := mul_pos (pow_pos (by linarith : (0:ℝ) < 354/100 - t) 4) (by linarith : (0:ℝ) < 454/100 - t)
  have p6 : (0 : ℝ) < (354/100 - t) ^ 3 * (454/100 - t) ^ 2 := mul_pos (pow_pos (by linarith : (0:ℝ) < 354/100 - t) 3) (pow_pos (by linarith : (0:ℝ) < 454/100 - t) 2)
  have p7 : (0 : ℝ) < (354/100 - t) ^ 2 * (454/100 - t) ^ 3 := mul_pos (pow_pos (by linarith : (0:ℝ) < 354/100 - t) 2) (pow_pos (by linarith : (0:ℝ) < 454/100 - t) 3)
  have p8 : (0 : ℝ) < (354/100 - t) * (454/100 - t) ^ 4 := mul_pos (by linarith : (0:ℝ) < 354/100 - t) (pow_pos (by linarith : (0:ℝ) < 454/100 - t) 4)
  have pA : (0 : ℝ) < (454/100 - t) ^ 5 := pow_pos (by linarith : (0:ℝ) < 454/100 - t) 5
  have d1 : (1 : ℝ) ≤ (t + 2) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt h2) 3
  have d2 : (1 : ℝ) ≤ (t + 1) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt h1) 2
  have d3 : (1 : ℝ) ≤ (t + 1) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt h1) 3
  have d4 : (1 : ℝ) ≤ (t + 1) ^ 4 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt h1) 4
  have hp1 : (22/5 : ℝ) ≤ t + 2 := by linarith [ht.1]
  have hp2 : (17/5 : ℝ) ≤ t + 1 := by linarith [ht.1]
  have hD1 : (22/5 : ℝ) ^ 3 * (17/5) ^ 2 ≤ (t + 2) ^ 3 * (t + 1) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hp1 3) (pow_le_pow_left₀ (by norm_num) hp2 2)
      (by positivity) (by positivity)
  have hD2 : (22/5 : ℝ) ^ 2 * (17/5) ^ 3 ≤ (t + 2) ^ 2 * (t + 1) ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hp1 2) (pow_le_pow_left₀ (by norm_num) hp2 3)
      (by positivity) (by positivity)
  have b1 : B1 ≤ (0.00203101968237 : ℝ) := by
    rw [hB1, div_le_iff₀ q1]
    have hm : (0.00203101968237 : ℝ) * ((22/5 : ℝ) ^ 3 * (17/5) ^ 2) ≥ 2 := by norm_num
    nlinarith [hD1, hm]
  have b2 : B2 ≤ (0.00262837841248 : ℝ) := by
    rw [hB2, div_le_iff₀ q2]
    have hm : (0.00262837841248 : ℝ) * ((22/5 : ℝ) ^ 2 * (17/5) ^ 3) ≥ 2 := by norm_num
    nlinarith [hD2, hm]
  have b3 : (0.01209372637944 : ℝ) ≤ B3 := by
    rw [hB3, le_div_iff₀ q3]
    have hD3 : (t + 2) ^ 2 * (t + 1) ^ 2 ≤ (9/2 : ℝ) ^ 2 * (7/2) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [ht.2]) 2)
        (pow_le_pow_left₀ (by positivity) (by linarith [ht.2]) 2) (by positivity) (by positivity)
    have hm : (0.01209372637944 : ℝ) * ((9/2 : ℝ) ^ 2 * (7/2) ^ 2) ≤ 3 := by norm_num
    nlinarith [hD3, hm]
  have b4 : (0.04146420472951 : ℝ) ≤ B4 := by
    rw [hB4, le_div_iff₀ q4]
    have hD4 : (t + 2) * (t + 1) ^ 3 ≤ (9/2 : ℝ) * (7/2) ^ 3 :=
      mul_le_mul (by linarith [ht.2]) (pow_le_pow_left₀ (by positivity) (by linarith [ht.2]) 3)
        (by positivity) (by positivity)
    have hm : (0.04146420472951 : ℝ) * ((9/2 : ℝ) * (7/2) ^ 3) ≤ 8 := by norm_num
    nlinarith [hD4, hm]
  have b5 : B5 ≤ (0.02244944385245 : ℝ) := by
    rw [hB5, div_le_iff₀ q5]
    have h4 : (17/5 : ℝ) ^ 4 ≤ (t + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hp2 4
    have hl : (0 : ℝ) ≤ 6 * log ((t + 2) / 3) := by linarith [hlogpos]
    have hm : 6 * log ((t + 2) / 3) ≤ 3 := by linarith [hlog2]
    have hx : (3 : ℝ) ≤ 0.02244944385245 * (t + 1) ^ 4 := by nlinarith [h4]
    linarith [hm, hx]
  have hbsum : (0.0264 : ℝ) ≤ -B1 - B2 + B3 + B4 - B5 := by linarith [b1, b2, b3, b4, b5]
  have hbsumpos : (0 : ℝ) ≤ -B1 - B2 + B3 + B4 - B5 := le_trans (by norm_num) hbsum
  -- the `sigma0''''` contribution is nonnegative
  set S := log (1024 / (22972653/781250)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) with hS
  have hSpos : (0 : ℝ) ≤ S := by
    have hbody : log (1024 / (22972653/781250)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4) =
        log (1024 / (22972653/781250)) * (-B1 - B2 + B3 + B4 - B5) := by
      rw [hB1, hB2, hB3, hB4, hB5]
      ring
    rw [hS, hbody]
    exact div_nonneg (mul_nonneg hc0pos hbsumpos) hK.le
  -- the remaining three groups
  set T1 := 24 / (t + 1) ^ 4 with hT1
  set T2 := 12 / (354/100 - t) ^ 4 with hT2
  have t1 : T1 ≤ (24 : ℝ) := by
    rw [hT1, div_le_iff₀ q5]
    nlinarith [d4]
  have t2 : (0 : ℝ) ≤ T2 := by rw [hT2]; positivity
  set F1 := -6 / ((354/100 - t) ^ 4 * (454/100 - t)) with hF1
  set F2 := 8 / ((354/100 - t) ^ 3 * (454/100 - t) ^ 2) with hF2
  set F3 := 12 / ((354/100 - t) ^ 2 * (454/100 - t) ^ 3) with hF3
  set F4 := 24 / ((354/100 - t) * (454/100 - t) ^ 4) with hF4
  set F5 := 24 * log (354/100 - t) / (454/100 - t) ^ 5 with hF5
  have hd5 : (1 : ℝ) ≤ (354/100 - t) ^ 4 * (454/100 - t) := by
    have a : (1 : ℝ) ≤ (354/100 - t) ^ 4 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hu) 4
    nlinarith [a, hw]
  have hd6 : (1 : ℝ) ≤ (354/100 - t) ^ 3 * (454/100 - t) ^ 2 := by
    have a : (1 : ℝ) ≤ (354/100 - t) ^ 3 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hu) 3
    have b : (1 : ℝ) ≤ (454/100 - t) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hw) 2
    nlinarith [a, b]
  have hd7 : (1 : ℝ) ≤ (354/100 - t) ^ 2 * (454/100 - t) ^ 3 := by
    have a : (1 : ℝ) ≤ (354/100 - t) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hu) 2
    have b : (1 : ℝ) ≤ (454/100 - t) ^ 3 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hw) 3
    nlinarith [a, b]
  have hd8 : (1 : ℝ) ≤ (354/100 - t) * (454/100 - t) ^ 4 := by
    have b : (1 : ℝ) ≤ (454/100 - t) ^ 4 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_lt hw) 4
    nlinarith [b, hu]
  have f1 : (-6 : ℝ) ≤ F1 := by
    have hp : 6 / ((354/100 - t) ^ 4 * (454/100 - t)) ≤ 6 := by
      rw [div_le_iff₀ p5]
      nlinarith [hd5]
    rw [hF1]
    simpa [neg_div] using neg_le_neg hp
  have f2 : F2 ≤ (8 : ℝ) := by
    rw [hF2, div_le_iff₀ p6]
    nlinarith [hd6]
  have f3 : F3 ≤ (12 : ℝ) := by
    rw [hF3, div_le_iff₀ p7]
    nlinarith [hd7]
  have f4 : F4 ≤ (24 : ℝ) := by
    rw [hF4, div_le_iff₀ p8]
    nlinarith [hd8]
  have f5 : (0 : ℝ) ≤ F5 := by rw [hF5]; exact div_nonneg (by linarith [hue]) (le_of_lt pA)
  set E := -6 / ((354/100 - t) ^ 4 * (454/100 - t)) -
        8 / ((354/100 - t) ^ 3 * (454/100 - t) ^ 2) -
        12 / ((354/100 - t) ^ 2 * (454/100 - t) ^ 3) -
        24 / ((354/100 - t) * (454/100 - t) ^ 4) +
        24 * log (354/100 - t) / (454/100 - t) ^ 5 with hE
  have hEbound : (-50 : ℝ) ≤ E := by
    rw [hE, ← hF1, ← hF2, ← hF3, ← hF4, ← hF5]
    linarith [f1, f2, f3, f4, f5]
  have hgoal : S - T1 + T2 + (454/100) * E =
      log (1024 / (22972653/781250)) *
        (-2 / ((t + 2) ^ 3 * (t + 1) ^ 2) - 2 / ((t + 2) ^ 2 * (t + 1) ^ 3) +
          3 / ((t + 2) ^ 2 * (t + 1) ^ 2) + 8 / ((t + 2) * (t + 1) ^ 3) -
          6 * log ((t + 2) / 3) / (t + 1) ^ 4) / (1 - sigma 3 5 4) -
      24 / (t + 1) ^ 4 + 12 / (354/100 - t) ^ 4 +
      (454/100) * (-6 / ((354/100 - t) ^ 4 * (454/100 - t)) -
        8 / ((354/100 - t) ^ 3 * (454/100 - t) ^ 2) -
        12 / ((354/100 - t) ^ 2 * (454/100 - t) ^ 3) -
        24 / ((354/100 - t) * (454/100 - t) ^ 4) +
        24 * log (354/100 - t) / (454/100 - t) ^ 5) := by
    rw [hS, hT1, hT2, hE]
  linarith [hSpos, t1, t2, hEbound, hgoal]

set_option maxHeartbeats 2000000 in
private theorem panel_left :
    (3360877203/250000000000 : ℝ) ≤ ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 0 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (22972653/781250)) * sigma0 s + 4 * log (s + 1) -
        2 * log (354/100 - s) + (454/100) * (log (354/100 - s) / (454/100 - s)) -
        log (1038312/125000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) * (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) +
        4 / (s + 1) + 2 / (354/100 - s) +
        (454/100) * (-1 / ((354/100 - s) * (454/100 - s)) +
          log (354/100 - s) / (454/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (354/100 - s) ^ 2 +
        (454/100) * (-1 / ((354/100 - s) ^ 2 * (454/100 - s)) -
          2 / ((354/100 - s) * (454/100 - s) ^ 2) +
          2 * log (354/100 - s) / (454/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (354/100 - s) ^ 3 +
        (454/100) * (-2 / ((354/100 - s) ^ 3 * (454/100 - s)) -
          3 / ((354/100 - s) ^ 2 * (454/100 - s) ^ 2) -
          6 / ((354/100 - s) * (454/100 - s) ^ 3) +
          6 * log (354/100 - s) / (454/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) *
          (-2 / ((s + 2) ^ 3 * (s + 1) ^ 2) - 2 / ((s + 2) ^ 2 * (s + 1) ^ 3) +
            3 / ((s + 2) ^ 2 * (s + 1) ^ 2) + 8 / ((s + 2) * (s + 1) ^ 3) -
            6 * log ((s + 2) / 3) / (s + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (s + 1) ^ 4 + 12 / (354/100 - s) ^ 4 +
        (454/100) * (-6 / ((354/100 - s) ^ 4 * (454/100 - s)) -
          8 / ((354/100 - s) ^ 3 * (454/100 - s) ^ 2) -
          12 / ((354/100 - s) ^ 2 * (454/100 - s) ^ 3) -
          24 / ((354/100 - s) * (454/100 - s) ^ 4) +
          24 * log (354/100 - s) / (454/100 - s) ^ 5) with hK4
  have htay := taylor_cubic_lower (F := Fl) (F1 := K1) (F2 := K2) (F3 := K3) (F4 := K4)
    (a := (12/5 : ℝ)) (b := (49/20 : ℝ)) (m := (97/40 : ℝ)) (L := (-300 : ℝ))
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
  set X : ℝ := Fl (97/40) with hX
  set Y : ℝ := K1 (97/40) with hY
  set Z : ℝ := K2 (97/40) / 2 with hZ
  set W : ℝ := K3 (97/40) / 6 with hW
  set V : ℝ := (-300 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (12/5 : ℝ) (49/20),
      X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 + W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 +
      W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4) / (5 * t)) volume (12/5) (49/20) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (12/5:ℝ) ≤ 49/20)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (12/5 : ℝ) (49/20 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (12/5) (49/20) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (12/5:ℝ) ≤ 49/20)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 +
        W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4) / (5 * t) ≤
      ∫ t in (12/5 : ℝ)..(49/20 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 +
        W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 +
        W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (12/5:ℝ) ≤ 49/20)] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 +
        W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4) / t =
      (X - Y * (97/40) + Z * (97/40) ^ 2 - W * (97/40) ^ 3 + V * (97/40) ^ 4) * log ((49/20) / (12/5)) +
        (Y - 2 * Z * (97/40) + 3 * W * (97/40) ^ 2 - 4 * V * (97/40) ^ 3) * ((49/20) - (12/5)) +
        (Z - 3 * W * (97/40) + 6 * V * (97/40) ^ 2) * ((49/20) ^ 2 - (12/5) ^ 2) / 2 +
        (W - 4 * V * (97/40)) * ((49/20) ^ 3 - (12/5) ^ 3) / 3 +
        V * ((49/20) ^ 4 - (12/5) ^ 4) / 4 :=
    integral_envelope (a := (12/5:ℝ)) (b := (49/20:ℝ)) (m := (97/40:ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) (by norm_num) (by norm_num)
  set L0 : ℝ := log (49/48) with hL0
  have hL0eq : log ((49/20) / (12/5)) = L0 := by rw [hL0]; norm_num
  set J1 : ℝ := (1/20) - (97/40) * L0 with hJ1
  set J2 : ℝ := (97/40) ^ 2 * L0 - 2 * (97/40) * (1/20) + (((49/20) ^ 2 - (12/5) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(97/40) ^ 3 * L0 + 3 * (97/40) ^ 2 * (1/20) - 3 * (97/40) * (((49/20) ^ 2 - (12/5) ^ 2) / 2) +
    (((49/20) ^ 3 - (12/5) ^ 3) / 3) with hJ3
  set J4 : ℝ := (97/40) ^ 4 * L0 - 4 * (97/40) ^ 3 * (1/20) + 6 * (97/40) ^ 2 * (((49/20) ^ 2 - (12/5) ^ 2) / 2) -
    4 * (97/40) * (((49/20) ^ 3 - (12/5) ^ 3) / 3) + (((49/20) ^ 4 - (12/5) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (97/40) + Z * (97/40) ^ 2 - W * (97/40) ^ 3 + V * (97/40) ^ 4) *
        log ((49/20) / (12/5)) +
        (Y - 2 * Z * (97/40) + 3 * W * (97/40) ^ 2 - 4 * V * (97/40) ^ 3) * ((49/20) - (12/5)) +
        (Z - 3 * W * (97/40) + 6 * V * (97/40) ^ 2) * ((49/20) ^ 2 - (12/5) ^ 2) / 2 +
        (W - 4 * V * (97/40)) * ((49/20) ^ 3 - (12/5) ^ 3) / 3 +
        V * ((49/20) ^ 4 - (12/5) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_49_48_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_49_48_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_49_48_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_49_48_bounds.1]
  have hbp1 : (3.26029858666497149 : ℝ) * L0 ≤ X * L0 := by
    have hx : (3.26029858666497149 : ℝ) ≤ X := by
      rw [hX]
      exact ker_X_1
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_49_48_bounds.1]))
  have hbp2 : (1.63329464104997761 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.63329464104997761 : ℝ) := by
      rw [hY]
      exact ker_B_1
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-1.01705356855037754 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-1.01705356855037754 : ℝ) ≤ Z := by
      rw [hZ]
      exact ker_C_1
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (0 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (0 : ℝ) := by
      rw [hW]
      exact ker_D_1
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (3.26029858666497149 : ℝ) * L0 + (1.63329464104997761) * J1 +
        (-1.01705356855037754) * J2 + 0 * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (3360877203/250000000000 : ℝ) * 5 ≤
      (3.26029858666497149 : ℝ) * L0 + (1.63329464104997761) * J1 +
        (-1.01705356855037754) * J2 + 0 * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_49_48_bounds.2
    linarith [hb]
  calc (3360877203/250000000000 : ℝ)
      ≤ (1/5) * ((3.26029858666497149 : ℝ) * L0 + (1.63329464104997761) * J1 +
        (-1.01705356855037754) * J2 + 0 * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (97/40) + Z * (97/40) ^ 2 - W * (97/40) ^ 3 + V * (97/40) ^ 4) *
          log ((49/20) / (12/5)) +
          (Y - 2 * Z * (97/40) + 3 * W * (97/40) ^ 2 - 4 * V * (97/40) ^ 3) * ((49/20) - (12/5)) +
          (Z - 3 * W * (97/40) + 6 * V * (97/40) ^ 2) * ((49/20) ^ 2 - (12/5) ^ 2) / 2 +
          (W - 4 * V * (97/40)) * ((49/20) ^ 3 - (12/5) ^ 3) / 3 +
          V * ((49/20) ^ 4 - (12/5) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 +
          W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (12/5 : ℝ)..(49/20 : ℝ), (X + Y * (t - 97/40) + Z * (t - 97/40) ^ 2 +
          W * (t - 97/40) ^ 3 + V * (t - 97/40) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (12/5 : ℝ)..(49/20 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 0 t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (12/5:ℝ) ≤ 49/20)] at ht
        have h := tableKernel_zero_eq (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [h]

set_option maxHeartbeats 2000000 in
private theorem panel_right :
    (13491091189/1000000000000 : ℝ) ≤ ∫ t in (49/20 : ℝ)..(5/2 : ℝ), tableKernel 0 t := by
  have hK : (0 : ℝ) < 1 - sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  set Fl : ℝ → ℝ := fun s : ℝ => log (1024 / (22972653/781250)) * sigma0 s + 4 * log (s + 1) -
        2 * log (354/100 - s) + (454/100) * (log (354/100 - s) / (454/100 - s)) -
        log (1038312/125000) with hFl
  set K1 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) * (log ((s + 2) / 3) / (s + 1)) / (1 - sigma 3 5 4) +
        4 / (s + 1) + 2 / (354/100 - s) +
        (454/100) * (-1 / ((354/100 - s) * (454/100 - s)) +
          log (354/100 - s) / (454/100 - s) ^ 2) with hK1
  set K2 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) *
          ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) / (1 - sigma 3 5 4) -
        4 / (s + 1) ^ 2 + 2 / (354/100 - s) ^ 2 +
        (454/100) * (-1 / ((354/100 - s) ^ 2 * (454/100 - s)) -
          2 / ((354/100 - s) * (454/100 - s) ^ 2) +
          2 * log (354/100 - s) / (454/100 - s) ^ 3) with hK2
  set K3 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) *
          (1 / ((s + 2) ^ 2 * (s + 1) ^ 2) - 3 / ((s + 2) * (s + 1) ^ 2) +
            2 * log ((s + 2) / 3) / (s + 1) ^ 3) / (1 - sigma 3 5 4) +
        8 / (s + 1) ^ 3 + 4 / (354/100 - s) ^ 3 +
        (454/100) * (-2 / ((354/100 - s) ^ 3 * (454/100 - s)) -
          3 / ((354/100 - s) ^ 2 * (454/100 - s) ^ 2) -
          6 / ((354/100 - s) * (454/100 - s) ^ 3) +
          6 * log (354/100 - s) / (454/100 - s) ^ 4) with hK3
  set K4 : ℝ → ℝ := fun s : ℝ =>
        log (1024 / (22972653/781250)) *
          (-2 / ((s + 2) ^ 3 * (s + 1) ^ 2) - 2 / ((s + 2) ^ 2 * (s + 1) ^ 3) +
            3 / ((s + 2) ^ 2 * (s + 1) ^ 2) + 8 / ((s + 2) * (s + 1) ^ 3) -
            6 * log ((s + 2) / 3) / (s + 1) ^ 4) / (1 - sigma 3 5 4) -
        24 / (s + 1) ^ 4 + 12 / (354/100 - s) ^ 4 +
        (454/100) * (-6 / ((354/100 - s) ^ 4 * (454/100 - s)) -
          8 / ((354/100 - s) ^ 3 * (454/100 - s) ^ 2) -
          12 / ((354/100 - s) ^ 2 * (454/100 - s) ^ 3) -
          24 / ((354/100 - s) * (454/100 - s) ^ 4) +
          24 * log (354/100 - s) / (454/100 - s) ^ 5) with hK4
  have htay := taylor_cubic_lower (F := Fl) (F1 := K1) (F2 := K2) (F3 := K3) (F4 := K4)
    (a := (49/20 : ℝ)) (b := (5/2 : ℝ)) (m := (99/40 : ℝ)) (L := (-300 : ℝ))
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
  set X : ℝ := Fl (99/40) with hX
  set Y : ℝ := K1 (99/40) with hY
  set Z : ℝ := K2 (99/40) / 2 with hZ
  set W : ℝ := K3 (99/40) / 6 with hW
  set V : ℝ := (-300 : ℝ) / 24 with hV
  have henv : ∀ t ∈ Icc (49/20 : ℝ) (5/2),
      X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 + W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4 ≤ Fl t := by
    intro t ht
    have h := htay t ht
    rw [hX, hY, hZ, hW, hV]
    exact h
  have hInt5 : IntervalIntegrable (fun t : ℝ => (X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 +
      W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4) / (5 * t)) volume (49/20) (5/2) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (49/20:ℝ) ≤ 5/2)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hFl_cont : ContinuousOn Fl (Set.uIcc (49/20 : ℝ) (5/2 : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (ker_hasDerivAt (by linarith [ht.1]) (by linarith [ht.2]) hK).continuousAt.continuousWithinAt
  have hFint : IntervalIntegrable (fun t : ℝ => Fl t / (5 * t)) volume (49/20) (5/2) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hFl_cont
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (49/20:ℝ) ≤ 5/2)] at ht
      exact ne_of_gt (by linarith [ht.1])
  have hmono : ∫ t in (49/20 : ℝ)..(5/2 : ℝ), (X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 +
        W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4) / (5 * t) ≤
      ∫ t in (49/20 : ℝ)..(5/2 : ℝ), Fl t / (5 * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt5 hFint
    intro t ht
    exact div_le_div_of_nonneg_right (henv t ht) (by linarith [ht.1])
  have hsplit : ∫ t in (49/20 : ℝ)..(5/2 : ℝ), (X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 +
        W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4) / (5 * t) =
      (1/5) * ∫ t in (49/20 : ℝ)..(5/2 : ℝ), (X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 +
        W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (49/20:ℝ) ≤ 5/2)] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  have hval : ∫ t in (49/20 : ℝ)..(5/2 : ℝ), (X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 +
        W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4) / t =
      (X - Y * (99/40) + Z * (99/40) ^ 2 - W * (99/40) ^ 3 + V * (99/40) ^ 4) * log ((5/2) / (49/20)) +
        (Y - 2 * Z * (99/40) + 3 * W * (99/40) ^ 2 - 4 * V * (99/40) ^ 3) * ((5/2) - (49/20)) +
        (Z - 3 * W * (99/40) + 6 * V * (99/40) ^ 2) * ((5/2) ^ 2 - (49/20) ^ 2) / 2 +
        (W - 4 * V * (99/40)) * ((5/2) ^ 3 - (49/20) ^ 3) / 3 +
        V * ((5/2) ^ 4 - (49/20) ^ 4) / 4 :=
    integral_envelope (a := (49/20:ℝ)) (b := (5/2:ℝ)) (m := (99/40:ℝ))
      (X := X) (B := Y) (C := Z) (D := W) (E := V) (by norm_num) (by norm_num)
  set L0 : ℝ := log (50/49) with hL0
  have hL0eq : log ((5/2) / (49/20)) = L0 := by rw [hL0]; norm_num
  set J1 : ℝ := (1/20) - (99/40) * L0 with hJ1
  set J2 : ℝ := (99/40) ^ 2 * L0 - 2 * (99/40) * (1/20) + (((5/2) ^ 2 - (49/20) ^ 2) / 2) with hJ2
  set J3 : ℝ := -(99/40) ^ 3 * L0 + 3 * (99/40) ^ 2 * (1/20) - 3 * (99/40) * (((5/2) ^ 2 - (49/20) ^ 2) / 2) +
    (((5/2) ^ 3 - (49/20) ^ 3) / 3) with hJ3
  set J4 : ℝ := (99/40) ^ 4 * L0 - 4 * (99/40) ^ 3 * (1/20) + 6 * (99/40) ^ 2 * (((5/2) ^ 2 - (49/20) ^ 2) / 2) -
    4 * (99/40) * (((5/2) ^ 3 - (49/20) ^ 3) / 3) + (((5/2) ^ 4 - (49/20) ^ 4) / 4) with hJ4
  have hregroup : (X - Y * (99/40) + Z * (99/40) ^ 2 - W * (99/40) ^ 3 + V * (99/40) ^ 4) *
        log ((5/2) / (49/20)) +
        (Y - 2 * Z * (99/40) + 3 * W * (99/40) ^ 2 - 4 * V * (99/40) ^ 3) * ((5/2) - (49/20)) +
        (Z - 3 * W * (99/40) + 6 * V * (99/40) ^ 2) * ((5/2) ^ 2 - (49/20) ^ 2) / 2 +
        (W - 4 * V * (99/40)) * ((5/2) ^ 3 - (49/20) ^ 3) / 3 +
        V * ((5/2) ^ 4 - (49/20) ^ 4) / 4 =
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 := by
    rw [hL0eq, hJ1, hJ2, hJ3, hJ4]
    ring
  have hJ1neg : J1 < 0 := by rw [hJ1, hL0]; linarith [log_50_49_bounds.1]
  have hJ2pos : 0 < J2 := by rw [hJ2, hL0]; linarith [log_50_49_bounds.1]
  have hJ3neg : J3 < 0 := by rw [hJ3, hL0]; linarith [log_50_49_bounds.1]
  have hJ4pos : 0 < J4 := by rw [hJ4, hL0]; linarith [log_50_49_bounds.1]
  have hbp1 : (3.33931140119558778 : ℝ) * L0 ≤ X * L0 := by
    have hx : (3.33931140119558778 : ℝ) ≤ X := by
      rw [hX]
      exact ker_X_2
    exact mul_le_mul_of_nonneg_right hx (le_of_lt (by rw [hL0]; linarith [log_50_49_bounds.1]))
  have hbp2 : (1.52494491032290904 : ℝ) * J1 ≤ Y * J1 := by
    have hy : Y ≤ (1.52494491032290904 : ℝ) := by
      rw [hY]
      exact ker_B_2
    exact mul_le_mul_of_nonpos_right hy (le_of_lt hJ1neg)
  have hbp3 : (-1.15352740497694108 : ℝ) * J2 ≤ Z * J2 := by
    have hz : (-1.15352740497694108 : ℝ) ≤ Z := by
      rw [hZ]
      exact ker_C_2
    exact mul_le_mul_of_nonneg_right hz (le_of_lt hJ2pos)
  have hbp4 : (0 : ℝ) * J3 ≤ W * J3 := by
    have hw : W ≤ (0 : ℝ) := by
      rw [hW]
      exact ker_D_2
    exact mul_le_mul_of_nonpos_right hw (le_of_lt hJ3neg)
  have hsum : (3.33931140119558778 : ℝ) * L0 + (1.52494491032290904) * J1 +
        (-1.15352740497694108) * J2 + 0 * J3 + V * J4 ≤
      X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4 :=
    add_le_add (add_le_add (add_le_add (add_le_add hbp1 hbp2) hbp3) hbp4) (le_refl _)
  have hmain : (13491091189/1000000000000 : ℝ) * 5 ≤
      (3.33931140119558778 : ℝ) * L0 + (1.52494491032290904) * J1 +
        (-1.15352740497694108) * J2 + 0 * J3 + V * J4 := by
    rw [hJ1, hJ2, hJ3, hJ4, hV, hL0]
    have hb := log_50_49_bounds.2
    linarith [hb]
  calc (13491091189/1000000000000 : ℝ)
      ≤ (1/5) * ((3.33931140119558778 : ℝ) * L0 + (1.52494491032290904) * J1 +
        (-1.15352740497694108) * J2 + 0 * J3 + V * J4) := by
        linarith [hmain]
    _ ≤ (1/5) * (X * L0 + Y * J1 + Z * J2 + W * J3 + V * J4) := by linarith [hsum]
    _ = (1/5) * ((X - Y * (99/40) + Z * (99/40) ^ 2 - W * (99/40) ^ 3 + V * (99/40) ^ 4) *
          log ((5/2) / (49/20)) +
          (Y - 2 * Z * (99/40) + 3 * W * (99/40) ^ 2 - 4 * V * (99/40) ^ 3) * ((5/2) - (49/20)) +
          (Z - 3 * W * (99/40) + 6 * V * (99/40) ^ 2) * ((5/2) ^ 2 - (49/20) ^ 2) / 2 +
          (W - 4 * V * (99/40)) * ((5/2) ^ 3 - (49/20) ^ 3) / 3 +
          V * ((5/2) ^ 4 - (49/20) ^ 4) / 4) := by rw [← hregroup]
    _ = (1/5) * ∫ t in (49/20 : ℝ)..(5/2 : ℝ), (X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 +
          W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4) / t := by rw [← hval]
    _ = ∫ t in (49/20 : ℝ)..(5/2 : ℝ), (X + Y * (t - 99/40) + Z * (t - 99/40) ^ 2 +
          W * (t - 99/40) ^ 3 + V * (t - 99/40) ^ 4) / (5 * t) := by rw [← hsplit]
    _ ≤ ∫ t in (49/20 : ℝ)..(5/2 : ℝ), Fl t / (5 * t) := hmono
    _ = ∫ t in (49/20 : ℝ)..(5/2 : ℝ), tableKernel 0 t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (49/20:ℝ) ≤ 5/2)] at ht
        have h := tableKernel_zero_eq (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [h]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[12/5, 49/20]` of `a_{1,4}`:
quadrature value 0.013443554130, stated bound leaves 4.53e-08. MEDIUM. -/
theorem leaf_left :
    (3360877203/250000000000 : ℝ) ≤ ∫ t in (12/5 : ℝ)..(49/20 : ℝ), tableKernel 0 t := by
  exact panel_left

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, right half panel `[49/20, 5/2]` of `a_{1,4}`:
quadrature value 0.013491136505, stated bound leaves 4.53e-08. MEDIUM. -/
theorem leaf_right :
    (13491091189/1000000000000 : ℝ) ≤ ∫ t in (49/20 : ℝ)..(5/2 : ℝ), tableKernel 0 t := by
  exact panel_right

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
