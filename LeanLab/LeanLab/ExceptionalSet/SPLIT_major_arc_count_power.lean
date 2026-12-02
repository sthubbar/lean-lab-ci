/-
Split of `major_arc_count_power` of `LeanLab.ExceptionalSet.SPLIT_theorem51` into three
leaves, all at the same concrete data as the parent: `M = 2x + 1`, `Φ(j) = log p` on the primes
`p ≤ x`, the minor arcs the complement of the major arcs at level `Q = x^{1/10}`, the threshold
`T = M x / 4`, and the window `(x/2, x]`.

* LEAF 1 counts the even `n` in the window whose major arc part is at most `M x / 4`.
  For every `A > 0` the bound is `C x / (log x)^A` with one constant for all large `x`.
  The proof uses Heath-Brown's weighted count and the minor arc fourth moment.
* LEAF 2 is the first half of turning the log saving into a power saving: `(log x)^4 ≤ x^{1/2}`
  for all large `x`. It is a statement about the real logarithm alone.
* LEAF 3 is the second half: a division inequality, `C x / L^4 ≤ C x^{1/2}` whenever `0 ≤ C`,
  `0 < x` and `L^4 ≤ x^{1/2}`.

The assembly `major_arc_count_power_split` takes the exponent `θ = 1/2`.
Its proof depends on the admitted division step.

OFF ROUTE, architect 2026-11-10: this split cannot work. LEAF 3 is false, refuted below by
`div_log_saving_le_sqrt_false` at `C = 1`, `x = 4`, `L = 1`.
For positive `C` and `x` and nonzero `L`, the upper bound on the quotient requires
`x^{1/2} ≤ L^4`. The parent `major_arc_count_power` needs a separate estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_theorem51
import LeanLab.ExceptionalSet.Feed1122CountLogSavingEnlarged
import LeanLab.ExceptionalSet.EnlargedMajorArcLogCount

namespace LeanLab.ExceptionalSet.BG2026
open Real Finset ArithmeticFunction
open ZMod
open LeanLab.ExceptionalSet.MV

noncomputable section

/-- OFF ROUTE, architect 2026-11-10, was LEAF 1 of 3: the split's LEAF 3 is false, see the header.
The count itself at the enlarged level `Q = x^{1/10}`, with a log saving
instead of a power saving: for every real `A > 0` there are a nonnegative constant `C` and
`X0 ≥ 1` such that for all `x ≥ X0` at most `C x / (log x)^A` of the even `n` in the window
`(x/2, x]` have major arc part of modulus at most `M x / 4`. This is the half where the arcs
`q ≤ x^{1/10}` are paid for, and it is strictly weaker than the power saving of the parent: a
bound `C x^θ` with `θ < 1` implies it, since `(log x)^A ≤ x^{1-θ}` for all large `x`.
The proof uses Heath-Brown 1985 Theorem 1 on two overlapping windows and the
minor arc fourth moment. -/
theorem count_log_saving_enlarged :
    ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (X0 : ℕ), 0 ≤ C ∧ 1 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        ((((Finset.Icc (x / 2 + 1) x).filter (fun n : ℕ => Even n ∧
              ‖majorPart (logPrimes x) (minorArcs x ((x : ℝ) ^ ((1 : ℝ) / 10)))
                (n : ZMod (Mx x))‖ ≤ (Mx x : ℝ) * x / 4)).card : ℕ) : ℝ)
          ≤ C * (x : ℝ) / Real.log x ^ A := by
  classical
  intro A hA
  obtain ⟨C, hC, hweighted⟩ := weighted_convolution_small_count A hA
  obtain ⟨θ, D, Xm, _, hθ, hD, _, hminor⟩ := minor_large_count_power
  obtain ⟨Xl, hlog⟩ := log_rpow_le_rpow_nat A (s := 1 - θ) (sub_pos.mpr hθ)
  refine ⟨C + D, max 16 (max Xm Xl), add_nonneg hC hD,
    le_trans (by norm_num : 1 ≤ (16 : ℕ)) (le_max_left _ _), ?_⟩
  intro x hx
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx16r : (16 : ℝ) ≤ x := by exact_mod_cast hx16
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : 1 ≤ x := by omega
  have hxlog : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hXm : Xm ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hXl : Xl ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  let m := minorArcs x ((x : ℝ) ^ ((1 : ℝ) / 10))
  let W := Finset.Icc (x / 2 + 1) x
  let weighted := W.filter (fun n : ℕ => Even n ∧
    ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖
       ≤ 3 * (x : ℝ) / 8)
  let minor := W.filter (fun n : ℕ =>
    (Mx x : ℝ) * x / 8 ≤
      ‖LeanLab.Routes.R0001.minorPart (logPrimes x) m (n : ZMod (Mx x))‖)
  have hcover : W.filter (fun n : ℕ => Even n ∧
      ‖majorPart (logPrimes x) m (n : ZMod (Mx x))‖ ≤ (Mx x : ℝ) * x / 4) ⊆
      weighted ∪ minor := by
    intro n hn
    obtain ⟨hnW, he, hmajor⟩ := mem_filter.mp hn
    rcases le_or_gt ((Mx x : ℝ) * x / 8)
      ‖LeanLab.Routes.R0001.minorPart (logPrimes x) m (n : ZMod (Mx x))‖ with hmin | hmin
    · exact mem_union_right _ (mem_filter.mpr ⟨hnW, hmin⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hnW, he, major_le_goldbach_add_minor x hx1 m _ hmajor hmin⟩)
  have hmin : (minor.card : ℝ) ≤ D * (x : ℝ) / Real.log x ^ A := by
    refine (hminor x hXm).trans ?_
    rw [le_div_iff₀ hxlog, mul_assoc]
    calc
      D * ((x : ℝ) ^ θ * Real.log (x : ℝ) ^ A) ≤
          D * ((x : ℝ) ^ θ * (x : ℝ) ^ (1 - θ)) := by
        gcongr
        exact hlog x hXl
      _ = D * (x : ℝ) := by
        rw [← Real.rpow_add hx0, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  calc
    _ ≤ ((weighted ∪ minor).card : ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ (weighted.card : ℝ) + (minor.card : ℝ) := by exact_mod_cast card_union_le _ _
    _ ≤ C * (x : ℝ) / Real.log x ^ A + D * (x : ℝ) / Real.log x ^ A :=
      add_le_add (hweighted x hx16) hmin
    _ = _ := by ring

/-- LEAF 2 of 3, the log saving against the power `x^{1/2}`: for all large `x` the fourth
power of `log x` is at most `x^{1/2}`. The estimate gives an upper bound on the denominator. -/
theorem log_four_le_sqrt :
    ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → Real.log x ^ 4 ≤ (x : ℝ) ^ ((1 : ℝ) / 2) := by
  -- `(log t)^4 = o(t^(1/2))` at `+∞`: `log = o(t^(1/8))`, and `(1/8) * 4 = 1/2`.
  have hlit : (fun t : ℝ => Real.log t ^ 4) =o[Filter.atTop]
      fun t : ℝ => t ^ ((1 : ℝ) / 2) := by
    have h0 := isLittleO_log_rpow_rpow_atTop (r := ((4 : ℕ) : ℝ)) (s := (1 : ℝ) / 2)
      (by norm_num)
    simpa only [Real.rpow_natCast] using h0
  -- hence eventually `(log t)^4 ≤ t^(1/2)`, by the little-o estimate against itself.
  have hev : ∀ᶠ t : ℝ in Filter.atTop, Real.log t ^ 4 ≤ t ^ ((1 : ℝ) / 2) := by
    filter_upwards [hlit.eventuallyLE, Filter.eventually_gt_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)] at ht
    exact ht
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Nat.ceil a, fun x hx => ha (x : ℝ) ?_⟩
  have h1 : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
  have h2 : ((Nat.ceil a : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  linarith

/-- OFF ROUTE, FALSE, architect 2026-11-10, was LEAF 3 of 3, refuted by `div_log_saving_le_sqrt_false`.
This step asserts `C x / L^4 ≤ C x^{1/2}` under `C ≥ 0`, `x > 0` and `L^4 ≤ x^{1/2}`.
At `L = 0` the hypothesis holds and Lean evaluates the quotient to zero.
The counterexample uses a positive denominator. -/
theorem div_log_saving_le_sqrt :
    ∀ C x L : ℝ, 0 ≤ C → 0 < x → L ^ 4 ≤ x ^ ((1 : ℝ) / 2) →
      C * x / L ^ 4 ≤ C * x ^ ((1 : ℝ) / 2) := by
  sorry

/-- The off-route assembly at `θ = 1/2` depends on the false division step. -/
theorem major_arc_count_power_split :
    ∃ (θ C : ℝ) (X0 : ℕ), 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧ 1 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        ((((Finset.Icc (x / 2 + 1) x).filter (fun n : ℕ => Even n ∧
              ‖majorPart (logPrimes x) (minorArcs x ((x : ℝ) ^ ((1 : ℝ) / 10)))
                (n : ZMod (Mx x))‖ ≤ (Mx x : ℝ) * x / 4)).card : ℕ) : ℝ)
          ≤ C * (x : ℝ) ^ θ := by
  obtain ⟨C₁, X₁, hC₁, hX₁, h₁⟩ := count_log_saving_enlarged ((4 : ℕ) : ℝ) (by norm_num)
  obtain ⟨X₂, h₂⟩ := log_four_le_sqrt
  refine ⟨(1 : ℝ) / 2, C₁, max (max X₁ X₂) 3, by norm_num, by norm_num, hC₁,
    le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro x hx
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have h3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
    linarith
  have hb := h₁ x hx1
  rw [Real.rpow_natCast] at hb
  have hlog := div_log_saving_le_sqrt C₁ (x : ℝ) (Real.log x) hC₁ hxpos (h₂ x hx2)
  exact le_trans hb hlog

/-- LEAF 3 is false: at `C = 1`, `x = 4`, `L = 1` its hypotheses hold, `1 ≤ 4^{1/2} = 2`, and
its conclusion reads `4 ≤ 2`. The true direction is `C x^{1/2} ≤ C x / L^4` when `0 < L`. -/
theorem div_log_saving_le_sqrt_false :
    ¬ (∀ C x L : ℝ, 0 ≤ C → 0 < x → L ^ 4 ≤ x ^ ((1 : ℝ) / 2) →
      C * x / L ^ 4 ≤ C * x ^ ((1 : ℝ) / 2)) := by
  intro h
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hc := h 1 4 1 (by norm_num) (by norm_num) (by rw [h4]; norm_num)
  rw [h4] at hc
  norm_num at hc

/-- The exact denominator condition for the scalar comparison when the factors are positive
and the denominator is nonzero. This is a lab auxiliary for the estimates on P0029 page 17. -/
theorem div_log_saving_le_sqrt_iff {C x L : ℝ} (hC : 0 < C) (hx : 0 < x) (hL : L ≠ 0) :
    C * x / L ^ 4 ≤ C * x ^ ((1 : ℝ) / 2) ↔ x ^ ((1 : ℝ) / 2) ≤ L ^ 4 := by
  have hroot : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  have hL4 : 0 < L ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hL) _
  have hdivide : C * x / x ^ ((1 : ℝ) / 2) = C * x ^ ((1 : ℝ) / 2) := by
    apply (div_eq_iff hroot.ne').2
    rw [mul_assoc, ← Real.rpow_add hx, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
      Real.rpow_one]
  rw [← hdivide]
  exact div_le_div_iff_of_pos_left (mul_pos hC hx) hL4 hroot

/-- Every fixed logarithmic upper bound eventually exceeds every fixed power bound with
exponent below one. This compares the scales in P0029 page 17 Theorems 4.3 and 5.1. -/
theorem logarithmic_bound_eventually_gt_power (A θ C D : ℝ)
    (hθ : θ < 1) (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ x : ℝ in Filter.atTop, D * x ^ θ < C * x / Real.log x ^ A := by
  have h := (isLittleO_log_rpow_rpow_atTop A (sub_pos.mpr hθ)).bound
    (half_pos (div_pos hC hD))
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with x hbound hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (Real.log_pos hx) _
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hbound
  apply (lt_div_iff₀ hlog).2
  calc
    D * x ^ θ * Real.log x ^ A ≤ D * x ^ θ * (C / D / 2 * x ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (D * (C / D / 2)) * (x ^ θ * x ^ (1 - θ)) := by ring
    _ = C / 2 * x := by
      rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
      field_simp
    _ < C * x := by nlinarith [mul_pos hC hx0]

#print axioms div_log_saving_le_sqrt_false

-- Axiom audit driver for the assembly.
#print axioms major_arc_count_power_split

end

end LeanLab.ExceptionalSet.BG2026
