/-
task8572: displacement of the FREE task8572 work out of BS2022GRH/DecompF6289.lean.

The rejected branch free-or-1/task8572 added, inside the existing file
LeanLab/LeanLab/BS2022GRH/DecompF6289.lean, two `def ... : Prop` markers, seven private
lemmas with open bodies, four closed endpoint log lemmas, and new proof bodies for the three
open LEAF blocks `brent_table_F6289_r2`, `brent_table_F6289_r3` and `brent_table_F6289_r4`.
That file sits on main with three sorries, and the branch would have carried it to eleven,
which the lab gate reports as an existing file gaining a sorry. This repair keeps main's
version of that file whole, so no existing statement moves and no existing file gains a
sorry, and the branch's new material lands here instead.

The decomposition is kept as it was cut, with three corrections, all of them leaves the
branch cut false. Six LEAF theorems carry the branch's open bodies: the two Dusart explicit
bounds for `pi`, the eight step integration by parts series for `liPV` with its remainder, and
the first two core inequalities. Both elastic comparisons are PROVED below on the cut where
they are true, and the second and third range blocks are restated as `*_of_leaves` and PROVED
from the leaves, so that leaf set is shown to be sufficient for the step it was cut for.

The three refutations. `li_core_r4` is false (below); and both elastic comparisons
`g1_mono` and `g2_mono` were cut with the hypothesis `2 <= x`, which is false, because the
comparison term has a pole inside `[2, inf)`. `liPV` is finite there, so the difference goes
off to `-inf` just past the pole while it is finite just before it. At the poles themselves,
`exp 1` for the first and `exp phi` for the second, `phi` the golden ratio, the left side
passes through `+7.4 * 10^6` and back. `g1_mono` is proved here on `[3, inf)` from the
in-tree `liPV_hasDeriv`, and `g2_mono` is proved here on `[exp (exp 1), inf)`, which is what
the branch's own doc comments said before the statements dropped it.

The fourth core inequality is NOT carried, because it is false as the branch cut it.
`li_core_r4` claimed `liPV x + 1/2 - x / (log x - 1 - 1 / log x) <= 4611.5` on
`(10^8, 5*10^9)`, but the inequality holds only up to `x = 10^8` itself, where the left side
is 3962.06; at `x = 10^9` it is 23342.4 and at `x = 5*10^9` it is 83861.5. Those are 30 digit
mpmath values, cross-checked against the known `li(10^8) - pi(10^8) = 754.37545` and
`li(10^9) - pi(10^9) = 1700.957`. The fourth range block therefore cannot be reached from the
Dusart 2010 lower bound at all, not merely with more work, and its proof body is carried here
only as `brent_table_F6289_r4_of_core`, conditional on the core inequality it would need.
The range block itself, `brent_table_F6289_r4` on main, stays open.

Two of the branch's additions are not carried. The `def Dusart1999_pi_lower : Prop` and
`def Dusart2010_pi_lower : Prop` markers, which no statement used and which the lab rules do
not allow a new module to add, are replaced by the two LEAF theorems with the same
statements. The four endpoint log lemmas (`log_1e6_ge`, `log_1e7_ge`, `log_1e8_ge`,
`log_5e9_ge`) are dropped: their only in-tree support, `log_ten_bounds` and the exp series
toolkit that proves it, is private inside DecompF6289 and cannot be named from a new module,
and Mathlib 4.35 has no bound on log 10. They are four lines each to redo next to a proof
that wants them.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV

namespace LeanLab.BS2022GRH

namespace DecompF6289Task8572

open Real
open LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Filter Topology

noncomputable section

/-! ### The bridge from `primeCount` to `Nat.primeCounting` -/

/-- `primeCount` at a natural number is `Nat.primeCounting` there. The same bridge,
`primeCount_natCast`, is private inside `LeanLab.BS2022GRH.DecompF6289`, so it is restated
here rather than imported. -/
private lemma primeCount_natCast (n : ℕ) :
    primeCount (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  unfold primeCount
  rw [Nat.floor_natCast]
  congr 1
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-! ### Dusart explicit lower bounds for `pi` -/

/-- LEAF: Dusart 1999, `pi x >= x / (log x - 1)` for `x >= 5393` at integers. This is the
lower bound the second range block of the Brent table split needs, and it is cited from the
paper, not in the tree. -/
theorem dusart1999_pi_lower :
    ∀ n : ℕ, 5393 ≤ n → (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: Dusart 2010, `pi x >= x / (log x - 1 - 1 / log x)` for `x >= 3594641` at
integers, the sharper lower bound the third and fourth range blocks need. Cited from the
paper, not in the tree. -/
theorem dusart2010_pi_lower :
    ∀ n : ℕ, 3594641 ≤ n →
      (n : ℝ) / (log (n : ℝ) - 1 - 1 / log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-! ### The eight step `liPV` series -/

/-! #### integration by parts helpers (copied from DecompF6289, which keeps them private) -/

private lemma hasDerivAt_inv_log_pow' (m : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
  have ht0 : (0 : ℝ) < t := by linarith
  rcases m with _ | m
  · have h0 : (fun s : ℝ => 1 / (log s) ^ 0) = fun _ => (1:ℝ) := by funext s; simp
    rw [h0]
    have hz : (-((0:ℕ) : ℝ) / (t * (log t) ^ (0 + 1))) = 0 := by norm_num
    rw [hz]
    exact hasDerivAt_const (x := t) (c := (1:ℝ))
  · have h1 : HasDerivAt (fun s : ℝ => log s) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun s : ℝ => (log s) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) t := by
      have hh := h1.pow (m + 1)
      convert hh using 1
      simp
    have h3 : HasDerivAt (fun s : ℝ => ((log s) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) / ((log t) ^ (m + 1)) ^ 2) t :=
      h2.inv (by have := log_pos (by linarith : (1:ℝ) < t); positivity)
    have hfun : (fun s : ℝ => 1 / (log s) ^ (m + 1)) = fun s => ((log s) ^ (m + 1))⁻¹ := by
      funext s; rw [one_div]
    rw [hfun]
    convert h3 using 1
    have hlt : (0:ℝ) < log t := log_pos (by linarith)
    have ht0' : t ≠ 0 := ht0.ne'
    have hl : log t ≠ 0 := hlt.ne'
    field_simp
    ring

private lemma inv_log_ibp' (m : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m)
      = (b / (log b) ^ m - a / (log a) ^ m)
        + (m : ℝ) * ∫ t in a..b, 1 / (log t) ^ (m + 1) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_inv_log_pow' m (le_trans ha ht.1)
  have hder_id : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s) 1 t :=
    fun t _ => hasDerivAt_id t
  have hcont : IntervalIntegrable (fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1)))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · refine continuousOn_id.mul ?_
      refine ContinuousOn.pow ?_ (m + 1)
      refine Real.continuousOn_log.mono ?_
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have : (1:ℝ) < t := by linarith [ht.1]
      linarith
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : (1:ℝ) < t := by linarith [ht.1]
      have h0 : (0:ℝ) < log t := log_pos ht1
      have : 0 < t * (log t) ^ (m + 1) := by positivity
      exact this.ne'
  have hcont1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ => 1 / (log s) ^ m) (v := fun s : ℝ => s)
    (u' := fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1))) (v' := fun _ => (1:ℝ))
    hder hder_id hcont hcont1
  simp only [mul_one] at hIBP
  have hkey : (∫ x in a..b, (-(m : ℝ) / (x * (log x) ^ (m + 1))) * x)
      = -(m : ℝ) * ∫ x in a..b, 1 / (log x) ^ (m + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx1 : (1:ℝ) < x := by linarith [hx.1]
    have hx0 : x ≠ 0 := by positivity
    have hlx : log x ≠ 0 := (log_pos hx1).ne'
    field_simp
  rw [hkey] at hIBP
  have e1 : (1 / (log b) ^ m) * b = b / (log b) ^ m := by ring
  have e2 : (1 / (log a) ^ m) * a = a / (log a) ^ m := by ring
  rw [e1, e2] at hIBP
  linarith [hIBP]

private lemma ii_inv_log' (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · refine Real.continuousOn_log.mono ?_
    intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases ht with h | h <;> linarith [h.1, h.2]
  · intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with h | h
    · exact (log_pos (by linarith [h.1])).ne'
    · exact (log_pos (by linarith [h.1])).ne'

private lemma ii_inv_log_pow' (m : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ m) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · refine ContinuousOn.pow ?_ m
    refine Real.continuousOn_log.mono ?_
    intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases ht with h | h <;> linarith [h.1, h.2]
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have h0 : (0:ℝ) < log t := by
      rcases ht with h | h <;> exact log_pos (by linarith [h.1])
    exact pow_ne_zero m h0.ne'

/-- LEAF: the eight step integration by parts expansion of `liPV` anchored at 1000, the
in-tree `liPV_series` carried four steps further, with the `8!` remainder. -/
theorem liPV_series8 (x : ℝ) (hx : (1000 : ℝ) ≤ x) :
    liPV x = liPV 2 + (∫ t in (2 : ℝ)..1000, 1 / log t)
      + ((x / log x - 1000 / log 1000) + (x / (log x) ^ 2 - 1000 / (log 1000) ^ 2)
         + 2 * (x / (log x) ^ 3 - 1000 / (log 1000) ^ 3)
         + 6 * (x / (log x) ^ 4 - 1000 / (log 1000) ^ 4)
         + 24 * (x / (log x) ^ 5 - 1000 / (log 1000) ^ 5)
         + 120 * (x / (log x) ^ 6 - 1000 / (log 1000) ^ 6)
         + 720 * (x / (log x) ^ 7 - 1000 / (log 1000) ^ 7)
         + 5040 * (x / (log x) ^ 8 - 1000 / (log 1000) ^ 8))
      + 40320 * ∫ t in (1000 : ℝ)..x, 1 / (log t) ^ 9 := by
  have h2x : (2:ℝ) ≤ x := by linarith
  have hs1 : (∫ t in (2:ℝ)..x, 1 / log t)
      = (∫ t in (2:ℝ)..1000, 1 / log t) + ∫ t in (1000:ℝ)..x, 1 / log t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_inv_log' 2 1000 (by norm_num) (by norm_num))
      (ii_inv_log' 1000 x (by norm_num) h2x)]
  have s1 := inv_log_ibp' 1 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s2 := inv_log_ibp' 2 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s3 := inv_log_ibp' 3 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s4 := inv_log_ibp' 4 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s5 := inv_log_ibp' 5 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s6 := inv_log_ibp' 6 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s7 := inv_log_ibp' 7 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  have s8 := inv_log_ibp' 8 (a := (1000:ℝ)) (b := x) (by norm_num) hx
  rw [liPV_eq_add h2x, hs1]
  simp only [pow_one] at s1
  linarith [s1, s2, s3, s4, s5, s6, s7, s8]

/-- LEAF: the eight step remainder is at most 500 up to `10^10`. -/
theorem li_rem8_le (x : ℝ) (hx : (1000 : ℝ) ≤ x) (hb : x ≤ (10 : ℝ) ^ 10) :
    40320 * ∫ t in (1000 : ℝ)..x, 1 / (log t) ^ 9 ≤ 500 := by
  sorry

/-! ### Monotonicity of the two elastic comparisons

The branch cut both of these with the hypothesis `2 ≤ x`. Both are false as cut, because the
comparison term has a pole inside `[2, ∞)`: `x / (log x - 1)` at `x = exp 1`, where the left
side of `g1` jumps from `+7.4 * 10^6` to `-7.4 * 10^6`, and `x / (log x - 1 - 1 / log x)` at
`x = exp phi`, where `phi` is the golden ratio. Measured with mpmath at 30 digits:
`g1 2.7 = 401.98` but `g1 2.75 = -235.12`, and `g2 5 = 423.91` but `g2 5.05 = -2695.28`.
The cuts below start above both poles, which is what the branch's own doc comments said
(`[e, ∞)` for the first and `[e^e, ∞)` for the second) before the statements dropped it.
-/

/-- The principal value `li` has derivative `1 / log x` above two. This is the in-tree
`LeanLab.BS2022GRH.SliceMass236.liPV_hasDeriv` with its proof copied here, so that this module
does not pull that module's import closure: `LiPV` alone already gives `liPV_eq_add`. -/
private theorem liPV_hasDeriv_local (x : ℝ) (hx : 2 < x) : HasDerivAt liPV (1 / log x) x := by
  have hcont (t : ℝ) (ht : 1 < t) : ContinuousAt (fun s : ℝ => 1 / log s) t := by
    exact continuousAt_const.div (continuousAt_log (by linarith : t ≠ 0)) (log_pos ht).ne'
  have hcc : ContinuousOn (fun t : ℝ => 1 / log t) (Set.uIcc 2 x) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    rw [Set.uIcc_of_le hx.le] at ht
    exact hcont t (by linarith [ht.1])
  have hint : IntervalIntegrable (fun t : ℝ => 1 / log t) volume 2 x := hcc.intervalIntegrable
  have hsm : StronglyMeasurableAtFilter (fun t : ℝ => 1 / log t) (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter (s := Set.Ioi (1 : ℝ)) isOpen_Ioi hcont x
      (show 1 < x by linarith)
  have hd := (integral_hasDerivAt_right hint hsm (hcont x (by linarith))).const_add (liPV 2)
  have heq : liPV =ᶠ[𝓝 x] (fun t => liPV 2 + ∫ s in (2 : ℝ)..t, 1 / log s) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact liPV_eq_add ht.le
  exact hd.congr_of_eventuallyEq heq

/-- `1 < log t` for `t ≥ 3`, so the two comparison denominators below are nonzero. -/
private lemma one_lt_log_of_three_le {t : ℝ} (ht : (3 : ℝ) ≤ t) : 1 < log t := by
  have h3 : (1 : ℝ) < log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) ht)

/-- `liPV t - t / (log t - 1)` is differentiable at every `t ≥ 3`. -/
private lemma differentiableAt_g1 (t : ℝ) (ht : (3 : ℝ) ≤ t) :
    DifferentiableAt ℝ (fun s : ℝ => liPV s - s / (log s - 1)) t := by
  have ht2 : (2 : ℝ) < t := by linarith
  have ht0 : 0 < t := by linarith
  have hL1 : 0 < log t - 1 := by linarith [one_lt_log_of_three_le ht]
  exact ((liPV_hasDeriv_local t ht2).sub
    ((hasDerivAt_id t).div ((Real.hasDerivAt_log ht0.ne').sub_const 1)
      hL1.ne')).differentiableAt

/-- The derivative of `liPV t - t / (log t - 1)` is `1 / (log t * (log t - 1) ^ 2)`, which is
positive: `1 / L - (L - 2) / (L - 1) ^ 2 = 1 / (L * (L - 1) ^ 2)` identically in `L`. -/
private lemma deriv_g1 (t : ℝ) (ht : (3 : ℝ) < t) :
    deriv (fun s : ℝ => liPV s - s / (log s - 1)) t
      = 1 / (log t * (log t - 1) ^ 2) := by
  have ht2 : (2 : ℝ) < t := by linarith
  have ht0 : 0 < t := by linarith
  have hL : 0 < log t := Real.log_pos (by linarith : (1 : ℝ) < t)
  have hL1 : 0 < log t - 1 := by linarith [one_lt_log_of_three_le ht.le]
  have hdiv : HasDerivAt (fun s : ℝ => s / (log s - 1))
      ((log t - 2) / (log t - 1) ^ 2) t := by
    have h := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0.ne').sub_const 1) hL1.ne'
    convert h using 1
    · ext s
      simp [Pi.div_apply]
    · simp only [id_eq]
      field_simp
      ring
  have hg : HasDerivAt (fun s : ℝ => liPV s - s / (log s - 1))
      (1 / log t - (log t - 2) / (log t - 1) ^ 2) t :=
    (liPV_hasDeriv_local t ht2).sub hdiv
  rw [hg.deriv]
  field_simp
  ring

/-- Monotonicity of `liPV x - x / (log x - 1)` on `[3, ∞)`. This is the branch's `g1_mono`
with its false hypothesis `2 ≤ x` replaced by `3 ≤ x`; see the section comment. PROVED from
the in-tree `liPV_hasDeriv`, not a leaf. -/
theorem g1_mono_of_three_le (x y : ℝ) (h1 : (3 : ℝ) ≤ x) (hxy : x ≤ y) :
    liPV x - x / (log x - 1) ≤ liPV y - y / (log y - 1) := by
  have hmono : MonotoneOn (fun t : ℝ => liPV t - t / (log t - 1)) (Set.Ici (3 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 3) ?_ ?_ ?_
    · exact DifferentiableOn.continuousOn (fun t ht =>
        (differentiableAt_g1 t ht).differentiableWithinAt)
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      exact (differentiableAt_g1 t ht.le).differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [deriv_g1 t ht]
      have hL : 0 < log t := Real.log_pos (by linarith : (1 : ℝ) < t)
      have hsq : 0 < (log t - 1) ^ 2 := by
        have : (0 : ℝ) < log t - 1 := by linarith [one_lt_log_of_three_le ht.le]
        positivity
      exact le_of_lt (one_div_pos.mpr (mul_pos hL hsq))
  exact hmono h1 (le_trans h1 hxy) hxy

/-- `2 < exp (exp 1)`, so every point of the second range is above two. -/
private lemma two_lt_expe : (2 : ℝ) < Real.exp (Real.exp 1) := by
  have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- `log t ≥ exp 1` for `t ≥ exp (exp 1)`, so the second denominator is past its pole. -/
private lemma exp_one_le_log_of_expe_le {t : ℝ} (ht : Real.exp (Real.exp 1) ≤ t) :
    Real.exp 1 ≤ log t := by
  have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) ht
  rwa [Real.log_exp] at h

/-- `0 < log t - 1 - 1 / log t` for `t ≥ exp (exp 1)`. The quadratic `L - 1 - 1 / L` has its
positive root at the golden ratio `phi`, and `exp 1 > phi`; the range here starts at
`log (exp (exp 1)) = exp 1`, which is past it. -/
private lemma denom_pos_of_expe_le {t : ℝ} (ht : Real.exp (Real.exp 1) ≤ t) :
    0 < log t - 1 - 1 / log t := by
  have he : Real.exp 1 ≤ log t := exp_one_le_log_of_expe_le ht
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hkey : (0 : ℝ) < Real.exp 1 - 1 - 1 / Real.exp 1 := by
    have hsq : (0 : ℝ) < Real.exp 1 * Real.exp 1 - Real.exp 1 - 1 := by
      nlinarith [Real.exp_one_gt_d9]
    rw [show Real.exp 1 - 1 - 1 / Real.exp 1
        = (Real.exp 1 * Real.exp 1 - Real.exp 1 - 1) / Real.exp 1 by field_simp]
    exact div_pos hsq hepos
  have hinv : 1 / log t ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le hepos he
  linarith

/-- The algebra of the derivative identity: with `D = L - 1 - 1 / L`, which makes
`L * D = L ^ 2 - L - 1`, the derivative of `liPV t - t / D` is `(3 L + 1) / (L ^ 3 D ^ 2)`. -/
private lemma g2_algebra (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (hDL : L * D = L ^ 2 - L - 1) :
    1 / L - (D - 1 - 1 / L ^ 2) / D ^ 2 = (3 * L + 1) / (L ^ 3 * D ^ 2) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hDne : D ≠ 0 := ne_of_gt hD
  field_simp
  have h2 : L ^ 2 * D ^ 2 = (L ^ 2 - L - 1) ^ 2 := by
    have h := congrArg (fun x => x ^ 2) hDL
    ring_nf at h ⊢
    exact h
  have h3 : L ^ 3 * D = L ^ 2 * (L ^ 2 - L - 1) := by
    calc L ^ 3 * D = L ^ 2 * (L * D) := by ring
      _ = L ^ 2 * (L ^ 2 - L - 1) := by rw [hDL]
  nlinarith [hDL, h2, h3]

/-- The derivative of `liPV t - t / (log t - 1 - 1 / log t)` on `t ≥ exp (exp 1)` is
`(3 log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2)`. -/
private lemma hasDerivAt_g2 (t : ℝ) (ht : Real.exp (Real.exp 1) ≤ t) :
    HasDerivAt (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s))
      ((3 * log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2)) t := by
  have ht2 : (2 : ℝ) < t := lt_of_lt_of_le two_lt_expe ht
  have ht0 : 0 < t := by linarith
  have hL : 0 < log t := by
    have h1' : Real.exp 1 ≤ log t := exp_one_le_log_of_expe_le ht
    linarith [Real.exp_one_gt_d9]
  have hD : 0 < log t - 1 - 1 / log t := denom_pos_of_expe_le ht
  have hinv_deriv : HasDerivAt (fun s : ℝ => (1 : ℝ) / log s) (-(1 / t) / (log t) ^ 2) t := by
    have h := (Real.hasDerivAt_log ht0.ne').inv hL.ne'
    convert h using 1 <;> first | (ext s; simp [one_div, Pi.inv_apply]) | (simp [one_div])
  have hden : HasDerivAt (fun s : ℝ => log s - 1 - 1 / log s)
      (1 / t - (-(1 / t) / (log t) ^ 2)) t := by
    have h := ((Real.hasDerivAt_log ht0.ne').sub_const 1).sub hinv_deriv
    convert h using 1 <;> simp [one_div]
  have hdiv : HasDerivAt (fun s : ℝ => s / (log s - 1 - 1 / log s))
      ((1 * (log t - 1 - 1 / log t) - t * (1 / t - (-(1 / t) / (log t) ^ 2)))
        / (log t - 1 - 1 / log t) ^ 2) t := by
    have h := (hasDerivAt_id t).div hden (ne_of_gt hD)
    convert h using 1
    · ext s; simp [Pi.div_apply]
    · simp only [id_eq]
  have hval : (1 / log t
        - (1 * (log t - 1 - 1 / log t) - t * (1 / t - (-(1 / t) / (log t) ^ 2)))
          / (log t - 1 - 1 / log t) ^ 2)
      = (3 * log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2) := by
    have hstep : t * (1 / t - (-(1 / t) / (log t) ^ 2)) = 1 + 1 / (log t) ^ 2 := by
      field_simp
      ring
    have hDL : log t * (log t - 1 - 1 / log t) = log t ^ 2 - log t - 1 := by
      field_simp
    rw [hstep]
    have hmain := g2_algebra (log t) (log t - 1 - 1 / log t) hL hD hDL
    convert hmain using 1
    ring
  have hg : HasDerivAt (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s))
      (1 / log t
        - (1 * (log t - 1 - 1 / log t) - t * (1 / t - (-(1 / t) / (log t) ^ 2)))
          / (log t - 1 - 1 / log t) ^ 2) t :=
    (liPV_hasDeriv_local t ht2).sub hdiv
  exact hg.congr_deriv hval

/-- The derivative of `liPV t - t / (log t - 1 - 1 / log t)` on `t ≥ exp (exp 1)`, in `deriv`
form. -/
private lemma deriv_g2 (t : ℝ) (ht : Real.exp (Real.exp 1) ≤ t) :
    deriv (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s)) t
      = (3 * log t + 1) / (log t ^ 3 * (log t - 1 - 1 / log t) ^ 2) :=
  (hasDerivAt_g2 t ht).deriv

/-- `liPV t - t / (log t - 1 - 1 / log t)` is differentiable at every `t ≥ exp (exp 1)`. -/
private lemma differentiableAt_g2 (t : ℝ) (ht : Real.exp (Real.exp 1) ≤ t) :
    DifferentiableAt ℝ (fun s : ℝ => liPV s - s / (log s - 1 - 1 / log s)) t :=
  (hasDerivAt_g2 t ht).differentiableAt

/-- Monotonicity of `liPV x - x / (log x - 1 - 1 / log x)` on `[exp (exp 1), infinity)`. The
branch cut this with `2 ≤ x`, which is false: the comparison term has a pole at `exp phi`,
`phi` the golden ratio, where the left side runs to `-infinity`. This is the second elastic
comparison on the range where it holds, as the branch's doc comment said, PROVED from
`liPV_hasDeriv` and the derivative identity above. -/
theorem g2_mono_of_expe_le (x y : ℝ) (h1 : Real.exp (Real.exp 1) ≤ x) (hxy : x ≤ y) :
    liPV x - x / (log x - 1 - 1 / log x) ≤
      liPV y - y / (log y - 1 - 1 / log y) := by
  have hmono : MonotoneOn (fun t : ℝ => liPV t - t / (log t - 1 - 1 / log t))
      (Set.Ici (Real.exp (Real.exp 1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact DifferentiableOn.continuousOn (fun t ht =>
        (differentiableAt_g2 t ht).differentiableWithinAt)
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      exact (differentiableAt_g2 t ht.le).differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [deriv_g2 t ht.le]
      have hL : 0 < log t := by
        have h1' : Real.exp 1 ≤ log t := exp_one_le_log_of_expe_le ht.le
        linarith [Real.exp_one_gt_d9]
      have hD : 0 < log t - 1 - 1 / log t := denom_pos_of_expe_le ht.le
      have hnum : (0 : ℝ) < 3 * log t + 1 := by linarith
      have hden : (0 : ℝ) < log t ^ 3 * (log t - 1 - 1 / log t) ^ 2 :=
        mul_pos (pow_pos hL 3) (pow_pos hD 2)
      exact le_of_lt (div_pos hnum hden)
  exact hmono h1 (le_trans h1 hxy) hxy

/-! ### The three core inequalities, one per range block -/

/-- LEAF: the core inequality of the second range block, `liPV x + 1/2 - x / (log x - 1)`
at most 4611.5 on `[10^6, 10^7]`. -/
theorem li_core_r2 (x : ℝ) (h1 : (10 : ℝ) ^ 6 ≤ x) (h2 : x ≤ (10 : ℝ) ^ 7) :
    liPV x + 1 / 2 - x / (log x - 1) ≤ 4611.5 := by
  sorry

/-- LEAF: the core inequality of the third range block, `liPV x + 1/2 - x / (log x - 1 -
1 / log x)` at most 4611.5 on `[10^7, 10^8]`. Measured 3962.06 at the right endpoint, so the
bound has 649 of room there; the same inequality on `(10^8, 5*10^9)` is false, see the header. -/
theorem li_core_r3 (x : ℝ) (h1 : (10 : ℝ) ^ 7 ≤ x) (h2 : x ≤ (10 : ℝ) ^ 8) :
    liPV x + 1 / 2 - x / (log x - 1 - 1 / log x) ≤ 4611.5 := by
  sorry

/-! ### The three range blocks, from the leaves -/

/-- The second range block of the split of the Brent table bound, proved from the leaves in
this file. This is the body the rejected branch wrote for
`LeanLab.BS2022GRH.DecompF6289.brent_table_F6289_r2`, which stays open on main. -/
theorem brent_table_F6289_r2_of_leaves :
    ∀ p : ℕ, p.Prime → 10 ^ 6 < p → p ≤ 10 ^ 7 →
      ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p _hp h1 h2
  have hpR : (10 : ℝ) ^ 6 ≤ (p : ℝ) := by
    have h6 : ((10 ^ 6 : ℕ) : ℝ) = (10 : ℝ) ^ 6 := by push_cast; ring
    rw [← h6]; exact_mod_cast h1.le
  have hpR2 : (p : ℝ) ≤ (10 : ℝ) ^ 7 := by
    have h7 : ((10 ^ 7 : ℕ) : ℝ) = (10 : ℝ) ^ 7 := by push_cast; ring
    rw [← h7]; exact_mod_cast h2
  have hcore : liPV (p : ℝ) + 1 / 2 - (p : ℝ) / (log (p : ℝ) - 1) ≤ 4611.5 :=
    li_core_r2 (p : ℝ) hpR hpR2
  have hpi : (p : ℝ) / (log (p : ℝ) - 1) ≤ (Nat.primeCounting p : ℝ) :=
    dusart1999_pi_lower p (by omega)
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  rw [hpc]
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by
    have hlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
      exact_mod_cast hreal
    omega
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-- The third range block of the split of the Brent table bound, proved from the leaves in
this file. This is the body the rejected branch wrote for
`LeanLab.BS2022GRH.DecompF6289.brent_table_F6289_r3`, which stays open on main. -/
theorem brent_table_F6289_r3_of_leaves :
    ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 8 →
      ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p _hp h1 h2
  have hpR : (10 : ℝ) ^ 7 ≤ (p : ℝ) := by
    have h7 : ((10 ^ 7 : ℕ) : ℝ) = (10 : ℝ) ^ 7 := by push_cast; ring
    rw [← h7]; exact_mod_cast h1.le
  have hpR2 : (p : ℝ) ≤ (10 : ℝ) ^ 8 := by
    have h8 : ((10 ^ 8 : ℕ) : ℝ) = (10 : ℝ) ^ 8 := by push_cast; ring
    rw [← h8]; exact_mod_cast h2
  have hcore : liPV (p : ℝ) + 1 / 2 - (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ))
      ≤ 4611.5 :=
    li_core_r3 (p : ℝ) hpR hpR2
  have hpi : (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ (Nat.primeCounting p : ℝ) :=
    dusart2010_pi_lower p (by omega)
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  rw [hpc]
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by
    have hlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
      exact_mod_cast hreal
    omega
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

/-- The fourth range block of the split of the Brent table bound, CONDITIONAL on the core
inequality it would need on `(10^8, 5*10^9)`. This is the body the rejected branch wrote for
`LeanLab.BS2022GRH.DecompF6289.brent_table_F6289_r4`, which stays open on main, with the
branch's false leaf `li_core_r4` replaced by a hypothesis. That hypothesis is refuted on the
range, see the header, so this is a reduction and not progress on the block. -/
theorem brent_table_F6289_r4_of_core
    (hcore : ∀ x : ℝ, (10 : ℝ) ^ 8 < x → x < (5 : ℝ) * 10 ^ 9 →
      liPV x + 1 / 2 - x / (log x - 1 - 1 / log x) ≤ 4611.5) :
    ∀ p : ℕ, p.Prime → 10 ^ 8 < p → p < 5 * 10 ^ 9 →
      ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p _hp h1 h2
  have hpR : (10 : ℝ) ^ 8 < (p : ℝ) := by
    have h8 : ((10 ^ 8 : ℕ) : ℝ) = (10 : ℝ) ^ 8 := by push_cast; ring
    rw [← h8]; exact_mod_cast h1
  have hpR2 : (p : ℝ) < (5 : ℝ) * 10 ^ 9 := by
    have h9 : ((5 * 10 ^ 9 : ℕ) : ℝ) = (5 : ℝ) * 10 ^ 9 := by push_cast; ring
    rw [← h9]; exact_mod_cast h2
  have hcore' : liPV (p : ℝ) + 1 / 2 - (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ))
      ≤ 4611.5 :=
    hcore (p : ℝ) hpR hpR2
  have hpi : (p : ℝ) / (log (p : ℝ) - 1 - 1 / log (p : ℝ)) ≤ (Nat.primeCounting p : ℝ) :=
    dusart2010_pi_lower p (by omega)
  have hpc : primeCount ((p : ℝ)) = (Nat.primeCounting p : ℝ) := primeCount_natCast p
  have hfl : ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) ≤ liPV (p : ℝ) + 1 / 2 := Int.floor_le _
  rw [hpc]
  have hreal : (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ)
      < ((4612 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) ≤ 4611 := by
    have hlt : ⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ) < 4612 := by
      exact_mod_cast hreal
    omega
  calc ((⌊liPV (p : ℝ) + 1 / 2⌋ : ℤ) : ℝ) - (Nat.primeCounting p : ℝ)
      = (((⌊liPV (p : ℝ) + 1 / 2⌋ - (Nat.primeCounting p : ℤ)) : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ ((4611 : ℤ) : ℝ) := by exact_mod_cast hz
    _ ≤ 4612 := by norm_num

end

end DecompF6289Task8572

end LeanLab.BS2022GRH
