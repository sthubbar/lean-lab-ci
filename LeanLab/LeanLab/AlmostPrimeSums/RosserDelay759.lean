/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
The dimension one delay model from DecompC169d.RosserDelay234.
Source commit 9d4c3a4010d42aedd9e7231bf94386019cfffccc of subfish-zhou/goldbach-lean.
Files JurkatRichert1965ChenDelayFunctions.lean and JurkatRichert1965ChenDelayMonotonicity.lean.
Copyright 2026 UyNewNas. Licensed under the Apache License, Version 2.0.
License text in ../BS2022GRH/LICENSE-Apache-2.0-task234.txt.
The port changes the imports and outer namespace.
-/
import Mathlib

namespace LeanLab.AlmostPrimeSums.RosserDelay759
open Real Finset Classical
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

/-- `false` selects the upper function; `true` selects the lower function. -/
def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A

/-- Finite method of steps for the weighted pair. The denominator is truncated
only outside the domain of integration, where its value is immaterial. -/
def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)

theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]

theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))

/-- One more step does not change the solution on the already constructed range. -/
theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]

theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih

/-- A globally defined weighted function, requiring only finitely many integrals
at any argument. The ceiling is only a choice of a sufficiently large step. -/
def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u

/-- Any sufficiently advanced finite step computes the global function exactly. -/
theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm

theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl

theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le

/-- The globally continuous delayed integrand, including an irrelevant extension
to the left of the initial endpoint. -/
def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)

theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

/-- The global integral equation, proved by stabilization, not assumed. -/
theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]

/-- The unweighted delay pair with arbitrary initial upper constant. -/
def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u

theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp

theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]

theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)

theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]

/-- Formula (5.7), for the explicitly constructed pair. -/
theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith

theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv


/-- The literal weighted differential equation (5.6) away from the endpoint. -/
theorem hasDerivAt_mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * delayFunction A b x)
      (delayFunction A (!b) (u - 1)) u := by
  apply (hasDerivAt_delayWeight A b hu).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact mul_delayFunction A b (by linarith)


theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))

theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))

/-- The normalization constant from Jurkat--Richert (5.5). -/
def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

/-- The actual global upper delay function, constructed by finite method of steps.
This is not the legacy placeholder `sieveFunctionF`. -/
def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false

/-- The actual global lower delay function, constructed by finite method of steps.
This is not the legacy placeholder `sieveFunctionf`. -/
def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true

theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu

theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu

theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false

theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true

theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu

theorem jr1965f_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u, jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu

theorem hasDerivAt_mul_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965F x) (jr1965f (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant false hu

theorem hasDerivAt_mul_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965f x) (jr1965F (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant true hu


theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu

theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le

/-- The first extended upper formula, Jurkat--Richert (5.8). -/
theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  nlinarith



/-- The constructed lower delay function agrees with the explicit formula
used in the sealed lower weight leaf on the full interval from 2 to 4.
Journal p. 1219 and Nathanson equations 9.27 and 9.28 cited there. -/
theorem jr1965f_eq_on_two_four {u : ℝ} (hu : 2 ≤ u) (hu4 : u ≤ 4) :
    jr1965f u = 2 * exp eulerMascheroniConstant * log (u - 1) / u := by
  have hr := jr1965f_integral_recurrence le_rfl hu
  have hi : (∫ t in (2 : ℝ)..u, jr1965F (t - 1)) =
      2 * exp eulerMascheroniConstant * log (u - 1) := by
    calc
      _ = ∫ t in (2 : ℝ)..u, 2 * exp eulerMascheroniConstant * (1 / (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [jr1965F_eq_of_le_three (by
          have := (uIcc_of_le hu ▸ ht).2
          linarith)]
        ring
      _ = 2 * exp eulerMascheroniConstant * ∫ t in (2 : ℝ)..u, 1 / (t - 1) :=
        intervalIntegral.integral_const_mul _ _
      _ = 2 * exp eulerMascheroniConstant * log (u - 1) := by
        rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => 1 / t) 1]
        norm_num only [show (2 : ℝ) - 1 = 1 by norm_num]
        rw [integral_one_div_of_pos (by norm_num) (by linarith), div_one]
  rw [jr1965f_initial le_rfl, mul_zero, zero_add, hi] at hr
  exact (eq_div_iff (by linarith : u ≠ 0)).mpr (by simpa only [mul_comm] using hr)


/-! Additional narrow port from JurkatRichert1965ChenDelayMonotonicity.lean.
Same source commit, copyright and Apache 2.0 attribution as the construction above.
The common limit is not identified with one here. Table 1 stays OPEN. -/
def delayDifference (A : ℝ) (u : ℝ) : ℝ :=
  delayWeight A false u - delayWeight A true u

theorem continuous_delayDifference (A : ℝ) : Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)

theorem delayDifference_initial (A : ℝ) {u : ℝ} (hu : u ≤ 2) :
    delayDifference A u = A := by
  simp [delayDifference, delayWeight_initial A _ hu, delayInitial]

theorem hasDerivAt_delayDifference (A : ℝ) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u := by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false, Bool.not_true, delayFunction, delayDifference]
  ring

/-- The renewal identity, including its initial endpoint. -/
theorem delayDifference_renewal (A : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u, delayDifference A t := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, delayDifference A t
  let R : ℝ → ℝ := fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc := continuous_delayDifference A
  have hP : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR : Continuous R := ((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x : ℝ) (hx : x ∈ interior (Set.Icc 2 u)) : HasDerivAt R 0 x := by
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_delayDifference A hx.1
    have hp := (hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq := ((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti : AntitoneOn R (Set.Icc 2 u) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono : MonotoneOn R (Set.Icc 2 u) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq : R u = R 2 := le_antisymm
    (hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
    (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
  have hi : P 2 = A := by
    change (∫ t in (1 : ℝ)..2, delayDifference A t) = A
    calc
      _ = ∫ _t in (1 : ℝ)..2, A := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A := by norm_num
  have hbase : R 2 = 0 := by
    dsimp [R]
    rw [delayDifference_initial A le_rfl, hi]
    norm_num [P]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R, P] at heq
  linarith

private theorem exists_first_zero_on {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Set.Icc a b)) (ha : 0 < H a) (hb : H b ≤ 0) :
    ∃ c ∈ Set.Ioc a b, H c = 0 ∧ ∀ x ∈ Set.Ico a c, 0 < H x := by
  have hex : ∃ x ∈ Set.Icc a b, H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
  let S := Set.Icc a b ∩ H ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne : S.Nonempty := by
    rcases hex with ⟨x, hx, hz⟩
    exact ⟨x, hx, hz⟩
  obtain ⟨c, hcS, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz : H c = 0 := hcS.2
  have hac : a < c := lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c, ⟨hac, hcS.1.2⟩, hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos : H x ≤ 0 := le_of_not_gt hpos
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos, ha.le⟩
  have hcy : c ≤ y := hmin ⟨⟨hy.1, hy.2.trans (hx.2.le.trans hcS.1.2)⟩, hyz⟩
  linarith [hy.2, hx.2]

/-- Strict positivity of the weighted difference, by its renewal identity. -/
theorem delayDifference_pos {A : ℝ} (hA : 0 < A) (u : ℝ) :
    0 < delayDifference A u := by
  by_cases hu : u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu' : 2 ≤ u := (lt_of_not_ge hu).le
  obtain ⟨c, hc, hzero, hbefore⟩ := exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t : ℝ) (ht : t < c) : 0 < delayDifference A t := by
    by_cases ht2 : t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le, ht⟩
  have hint : 0 < ∫ t in (c - 1)..c, delayDifference A t := by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1, ⟨le_rfl, by linarith⟩, hposbefore _ (by linarith)⟩
  have hrenew := delayDifference_renewal A hc.1.le
  rw [hzero, mul_zero] at hrenew
  linarith

/-- The strict gap (5.11), for the constructed pair and positive normalization. -/
theorem delayFunction_lower_lt_upper {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    delayFunction A true u < delayFunction A false u := by
  have h := delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)

theorem jr1965f_lt_jr1965F {u : ℝ} (hu : 0 < u) : jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu

/-- The unweighted differential equation on the open delay range. -/
theorem hasDerivAt_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u := by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp

theorem hasDerivAt_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu

theorem hasDerivAt_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu

private theorem hasDerivAt_jr1965F_initial {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u := by
  have hd := (hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd' : HasDerivAt (fun x : ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u := hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le

private theorem jr1965F_antitoneOn_before {c : ℝ}
    (hbefore : ∀ x ∈ Set.Ico 3 c, jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Set.Ioc 0 c) := by
  have hd (x : ℝ) (hx : x ∈ interior (Set.Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0 := by
    rw [interior_Ioc] at hx
    by_cases hx2 : x ≤ 2
    · have h := hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2' : 2 < x := lt_of_not_ge hx2
      have h := hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3 : x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le, hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)

private theorem jr1965f_monotoneOn_of_upper_antitone {c : ℝ}
    (hF : AntitoneOn jr1965F (Set.Ioc 0 c)) : MonotoneOn jr1965f (Set.Icc 2 c) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hx.1], hx.2.le⟩ (by linarith))

/-- The delayed lower function stays strictly below the current upper function.
At a first failure, the upper function is decreasing up to that point, hence the
lower one is increasing, contradicting the strict upper/lower gap. -/
theorem jr1965f_sub_one_lt_jr1965F {u : ℝ} (hu : 2 ≤ u) :
    jr1965f (u - 1) < jr1965F u := by
  by_cases hu3 : u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H : ℝ → ℝ := fun x => jr1965F x - jr1965f (x - 1)
  have hcont : ContinuousOn H (Set.Icc 3 u) := by
    apply (continuousOn_jr1965F.mono (fun _ hx =>
      lt_of_lt_of_le (by norm_num) hx.1)).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3 : 0 < H 3 := by
    dsimp [H]
    rw [jr1965f_initial (by norm_num), sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH : H u ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c, hc, hzero, hbefore⟩ :=
    exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF := jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf := jr1965f_monotoneOn_of_upper_antitone hF
  have hf' : jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1], by linarith⟩
      ⟨by linarith [hc.1], le_rfl⟩ (by linarith)
  have hgap := jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith

/-- The upper function is decreasing on the entire positive half-line. -/
theorem antitoneOn_jr1965F : AntitoneOn jr1965F (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy

/-- The lower function is increasing on the entire positive half-line. -/
theorem monotoneOn_jr1965f : MonotoneOn jr1965f (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le, hxy⟩ ⟨by linarith, le_rfl⟩ hxy


theorem jr1965F_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u ≤ jr1965DelayConstant := by
  have h := antitoneOn_jr1965F (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show u ∈ Set.Ioi 0 from lt_of_lt_of_le zero_lt_one hu) hu
  simpa [jr1965F_initial (by norm_num : (1 : ℝ) ≤ 2), jr1965DelayConstant] using h

theorem jr1965f_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965DelayConstant :=
  (jr1965f_lt_jr1965F (lt_of_lt_of_le zero_lt_one hu)).le.trans
    (jr1965F_le_delayConstant hu)




/-! Additional narrow port from JurkatRichert1965ChenDelayDecay.lean.
Same source commit, copyright and Apache 2.0 attribution as the construction above.
The common limit is not identified with one here. Table 1 stays OPEN. -/
theorem antitone_delayDifference {A : ℝ} (hA : 0 < A) :
    Antitone (delayDifference A) := by
  have hanti : AntitoneOn (delayDifference A) (Set.Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (continuous_delayDifference A).continuousOn
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      exact (hasDerivAt_delayDifference A hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      rw [(hasDerivAt_delayDifference A hu).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (delayDifference_pos hA _).le) (by linarith)
  intro u v huv
  by_cases hu : 2 ≤ u
  · exact hanti hu (hu.trans huv) huv
  · by_cases hv : v ≤ 2
    · rw [delayDifference_initial A hv, delayDifference_initial A (lt_of_not_ge hu).le]
    · have h := hanti (show (2 : ℝ) ∈ Set.Ici 2 by norm_num)
        (show v ∈ Set.Ici 2 from (lt_of_not_ge hv).le) (lt_of_not_ge hv).le
      rw [delayDifference_initial A (lt_of_not_ge hu).le]
      simpa only [delayDifference_initial A le_rfl] using h

/-- The renewal average is bounded by its left endpoint. -/
theorem mul_delayDifference_le_previous {A u : ℝ} (hA : 0 < A) (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u ≤ delayDifference A (u - 1) := by
  rw [delayDifference_renewal A hu]
  calc
    _ ≤ ∫ _t in (u - 1)..u, delayDifference A (u - 1) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuous_delayDifference A).intervalIntegrable _ _)
        (intervalIntegrable_const)
      intro t ht
      exact antitone_delayDifference hA ht.1
    _ = delayDifference A (u - 1) := by simp

theorem antitoneOn_exp_mul_delayDifference {A : ℝ} (hA : 0 < A) :
    AntitoneOn (fun u => Real.exp u * delayDifference A u) (Set.Ici 2) := by
  have hd (u : ℝ) (hu : 2 < u) :
      HasDerivAt (fun u => Real.exp u * delayDifference A u)
        (Real.exp u * delayDifference A u +
          Real.exp u * (-delayDifference A (u - 1) / (u - 1))) u :=
    (Real.hasDerivAt_exp u).mul (hasDerivAt_delayDifference A hu)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (Real.continuous_exp.mul (continuous_delayDifference A)).continuousOn
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    change deriv (fun u => Real.exp u * delayDifference A u) u ≤ 0
    rw [(hd u hu).deriv]
    have h : delayDifference A u ≤ delayDifference A (u - 1) / (u - 1) :=
      (le_div_iff₀ (show 0 < u - 1 by linarith)).2
      (by simpa [mul_comm] using mul_delayDifference_le_previous hA hu.le)
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    rw [neg_div]
    nlinarith

theorem delayDifference_le_exp {A u : ℝ} (hA : 0 < A) :
    delayDifference A u ≤ A * Real.exp 2 * Real.exp (-u) := by
  by_cases hu2 : 2 ≤ u
  · have h := antitoneOn_exp_mul_delayDifference hA
      (show (2 : ℝ) ∈ Set.Ici 2 by norm_num) hu2 hu2
    dsimp only at h
    rw [delayDifference_initial A le_rfl] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
    have heq : Real.exp u * delayDifference A u * Real.exp (-u) =
        delayDifference A u := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    rw [heq] at h'
    simpa only [mul_comm (Real.exp 2) A] using h'
  · rw [delayDifference_initial A (lt_of_not_ge hu2).le, mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hA.le
      (Real.one_le_exp_iff.mpr (by linarith))

/-- One constant controls the upper/lower gap on the entire source range. -/
theorem jr1965F_sub_jr1965f_le_exp {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u - jr1965f u ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  have hA : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  have hgap : jr1965F u - jr1965f u = delayDifference jr1965DelayConstant u / u := by
    simp [jr1965F, jr1965f, delayFunction, delayDifference, sub_div]
  rw [hgap]
  exact (div_le_self (delayDifference_pos hA u).le hu).trans
    (delayDifference_le_exp hA)

/-- The common limit is constructed from the lower function, not postulated. -/
def jr1965CommonLimit : ℝ := sSup (jr1965f '' Set.Ici 1)

private theorem bddAbove_jr1965f_image : BddAbove (jr1965f '' Set.Ici 1) :=
  ⟨jr1965DelayConstant, by
    rintro _ ⟨u, hu, rfl⟩
    exact jr1965f_le_delayConstant hu⟩

theorem jr1965f_le_commonLimit {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965CommonLimit :=
  le_csSup bddAbove_jr1965f_image ⟨u, hu, rfl⟩

theorem commonLimit_le_jr1965F {u : ℝ} (hu : 1 ≤ u) :
    jr1965CommonLimit ≤ jr1965F u := by
  unfold jr1965CommonLimit
  apply csSup_le (s := jr1965f '' Set.Ici 1) ⟨jr1965f 1, 1, by norm_num, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  change 1 ≤ t at ht
  rcases le_total t u with h | h
  · exact (monotoneOn_jr1965f (by change 0 < t; linarith)
      (by change 0 < u; linarith) h).trans
      (jr1965f_lt_jr1965F (by linarith)).le
  · exact (jr1965f_lt_jr1965F (by linarith : 0 < t)).le.trans
      (antitoneOn_jr1965F (by change 0 < u; linarith)
        (by change 0 < t; linarith) h)

theorem abs_jr1965F_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (commonLimit_le_jr1965F hu))]
  exact (sub_le_sub_left (jr1965f_le_commonLimit hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)

theorem abs_jr1965f_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (jr1965f_le_commonLimit hu)), neg_sub]
  exact (sub_le_sub_right (commonLimit_le_jr1965F hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)

theorem tendsto_jr1965F_commonLimit :
    Tendsto jr1965F atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965F_sub_commonLimit_le_exp hu

theorem tendsto_jr1965f_commonLimit :
    Tendsto jr1965f atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965f_sub_commonLimit_le_exp hu



end
end LeanLab.AlmostPrimeSums.RosserDelay759
