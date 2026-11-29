import LeanLab.HelfgottMajor.DQTailUnpaired
import Batteries.Tactic.OpenPrivate
import LeanLab.HelfgottMajor.ZeroCount1623

/-!
Split of `DQTailCountSplit.stieltjes_integral_le_tail` by envelope branch, burst-20261124 S1,
tag dq_ibp_split. P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4,
page 41 display 4.36 for the exponential branch and page 42 displays 4.37 to 4.41 for the
Gaussian branch. Each LEAF is the integration by parts for one branch of the envelope of
display 3.4 on page 10, with the boundary term that page 38 drops, and also asserts the
integrability needed to add the two branches. No new definitions.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DQTailIBPBranches
open Real LeanLab.HelfgottMajor MeasureTheory

open private countBound_le_bookTail from LeanLab.HelfgottMajor.DQTailUnpaired

private noncomputable def majorantWeight (q : ℕ) (T t : ℝ) :=
  2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T + (1/4) * (log t - log T)) +
    4 * ZeroCount1623.bookError q T

private noncomputable def countWeight (q : ℕ) (T t : ℝ) :=
  2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
    2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T

private theorem weight_comparison (q : ℕ) [NeZero q] {T t : ℝ} (hT : 100 ≤ T) (ht : T ≤ t) :
    0 ≤ countWeight q T t ∧ countWeight q T t ≤ majorantWeight q T t := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hTpos : 0 < T := by linarith
  have htpos : 0 < t := lt_of_lt_of_le hTpos ht
  have hqt : 1 ≤ (q:ℝ)*T := by nlinarith
  have hqt' : 1 ≤ (q:ℝ)*t := by nlinarith
  have hM : ZeroCount1623.bookMain q T ≤ ZeroCount1623.bookMain q t := by
    unfold ZeroCount1623.bookMain
    have harg : 1 ≤ (q:ℝ)*T/(2*π*exp 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hden : 2*π*exp 1 < 24 := by
        nlinarith [mul_lt_mul_of_pos_right pi_lt_four (exp_pos 1), exp_one_lt_three]
      nlinarith
    apply mul_le_mul _ _ (log_nonneg harg) (by positivity)
    · gcongr
    · apply log_le_log (by positivity)
      gcongr
  have hE : 0 ≤ ZeroCount1623.bookError q T := by
    unfold ZeroCount1623.bookError
    linarith [log_nonneg hqt]
  have hE' : 0 ≤ ZeroCount1623.bookError q t := by
    unfold ZeroCount1623.bookError
    linarith [log_nonneg hqt']
  constructor
  · unfold countWeight; linarith
  · have h := countBound_le_bookTail (q := q) hT ht
    unfold countWeight majorantWeight
    linarith

private theorem transfer_majorant (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T)
    {rate : ℝ → ℝ} (hm : Measurable rate) (hn : ∀ t ∈ Set.Ioi T, 0 ≤ rate t)
    (hi : IntegrableOn (fun t => rate t * majorantWeight q T t) (Set.Ioi T)) :
    IntegrableOn (fun t => rate t * countWeight q T t) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, rate t * countWeight q T t) ≤
      ∫ t in Set.Ioi T, rate t * majorantWeight q T t := by
  have h0 : ∀ t ∈ Set.Ioi T, 0 ≤ rate t * countWeight q T t := fun t ht =>
    mul_nonneg (hn t ht) (weight_comparison q hT ht.le).1
  have hle : ∀ t ∈ Set.Ioi T, rate t * countWeight q T t ≤ rate t * majorantWeight q T t :=
    fun t ht => mul_le_mul_of_nonneg_left (weight_comparison q hT ht.le).2 (hn t ht)
  have hmeas : Measurable (countWeight q T) := by
    unfold countWeight ZeroCount1623.bookMain ZeroCount1623.bookError
    fun_prop
  have hh : IntegrableOn (fun t => rate t * countWeight q T t) (Set.Ioi T) := by
    apply Integrable.mono hi (hm.mul hmeas).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖rate t * countWeight q T t‖ ≤ ‖rate t * majorantWeight q T t‖
    rw [Real.norm_of_nonneg (h0 t ht), Real.norm_of_nonneg ((h0 t ht).trans (hle t ht))]
    exact hle t ht
  refine ⟨hh, integral_mono_ae hh hi ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hle t ht

/-- LEAF: P0014 page 41, display 4.36, exponential branch f of t = e to the minus 0.1598 t.
Class MEDIUM, pure real analysis. Integration by parts on Ioi T against g of t =
2 bookMain t - 2 bookMain T + 2 bookError t - 2 bookError T, g of T = 0, g prime at most
2 countDensity, plus the constant 4 bookError T which gives 4 f of T bookError T. -/
theorem exp_branch_ibp (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    IntegrableOn (fun t => 0.1598 * exp (-0.1598 * t) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, 0.1598 * exp (-0.1598 * t) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) ≤
      2 * TailIntegral123.expTailIntegral q T +
        4 * exp (-0.1598 * |T|) * ZeroCount1623.bookError q T := by
  let rate := fun t : ℝ => 0.1598 * exp (-0.1598*t)
  have h := DQTailUnpaired.integrated_count_majorant q 0 T hT
  simp only [ite_true, add_zero, TailIntegral123.gaussianTailIntegral, DQTailUnpaired.branchEnv] at h
  have hi : IntegrableOn (fun t => rate t * majorantWeight q T t) (Set.Ioi T) := h.1
  obtain ⟨hi', hb⟩ := transfer_majorant q hT (rate := rate) (by dsimp [rate]; fun_prop)
    (fun _ _ => by dsimp [rate]; positivity) hi
  exact ⟨hi', hb.trans_eq h.2⟩

/-- LEAF: P0014 page 42, displays 4.37 to 4.41, Gaussian branch f of t =
e to the minus 0.1065 times t over pi delta squared, delta nonzero. Class MEDIUM.
Same integration by parts as `exp_branch_ibp`, minus f prime being
0.213 t over pi delta squared times f, since 2 times 0.1065 is 0.213. -/
theorem gaussian_branch_ibp (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    IntegrableOn (fun t => 0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T,
        0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) ≤
      2 * TailIntegral123.gaussianTailIntegral q δ T +
        4 * exp (-0.1065 * (|T| / (π * |δ|)) ^ 2) * ZeroCount1623.bookError q T := by
  let e := fun t : ℝ => 0.1598 * exp (-0.1598*t)
  let g := fun t : ℝ => 0.213 * t / (π * |δ|)^2 * exp (-0.1065 * (t / (π * |δ|))^2)
  have hT' := (le_max_right _ _).trans hT
  have h := DQTailUnpaired.integrated_count_majorant q δ T hT'
  have he := DQTailUnpaired.integrated_count_majorant q 0 T hT'
  simp only [if_neg hδ, DQTailUnpaired.branchEnv] at h
  simp only [ite_true, add_zero, TailIntegral123.gaussianTailIntegral, DQTailUnpaired.branchEnv] at he
  have hrate (s : ℝ) : 0.213 / (π * |δ|)^2 * (s * exp (-0.1065 * (s / (π * |δ|))^2)) = g s := by
    dsimp [g]; ring
  simp_rw [hrate] at h
  have hi : IntegrableOn (fun t => (e t+g t)*majorantWeight q T t) (Set.Ioi T) := h.1
  have hiE : IntegrableOn (fun t => e t*majorantWeight q T t) (Set.Ioi T) := he.1
  have hiG : IntegrableOn (fun t => g t*majorantWeight q T t) (Set.Ioi T) := by
    refine (hi.sub hiE).congr_fun (fun t ht => ?_) measurableSet_Ioi
    change (e t + g t)*_ - e t*_ = g t*_
    ring
  obtain ⟨hi', hb⟩ := transfer_majorant q hT' (rate := g) (by dsimp [g]; fun_prop)
    (fun t ht => by
      have hh : T < t := ht
      have ht0 : 0 ≤ t := by linarith
      dsimp [g]
      positivity) hiG
  have hadd : (∫ t in Set.Ioi T, (e t + g t)*majorantWeight q T t) =
      (∫ t in Set.Ioi T, e t*majorantWeight q T t) + ∫ t in Set.Ioi T, g t*majorantWeight q T t := by
    simp_rw [add_mul]
    exact integral_add hiE hiG
  have hh := h.2
  change (∫ t in Set.Ioi T, (e t + g t)*majorantWeight q T t) = _ at hh
  have heq : (∫ t in Set.Ioi T, e t * majorantWeight q T t) = _ := he.2
  rw [hadd, heq] at hh
  refine ⟨hi', hb.trans_eq ?_⟩
  linarith

end LeanLab.HelfgottMajor.DQTailIBPBranches
