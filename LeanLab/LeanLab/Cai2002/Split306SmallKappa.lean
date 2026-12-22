/-
Split306SmallKappa: Lemma 10 display 25 of BJS for the five constants kappa_(s0) with
s0 = 2, 2.2, 2.4, 2.6, 2.8, on the window s0 ≤ s ≤ s0 + 0.2 that the even case of Lemma 11 uses.
ROUTE BURST S6 burst-20261209, unit S6-01. Bordignon, Johnston and Starichkova, arXiv 2207.09452v6,
papers/P0009.pdf, Lemma 10 and display 27, pages 8 and 9. For 2 ≤ s ≤ 3 the paper has
  H(s) = (4 - s) e ^ (-2) - e ^ (-3) + 3 times the integral over t > 3 of e ^ (-t) / t,
and the right side of the display 27 form e ^ s H(s) / s decreases in s, so it is enough to
evaluate it at s0. Proved in SieveFunctionData713.lean: small_h25, H3_h25, leaf306_lemma10_25.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.SieveFunctionData713

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Lower bound for exp (-w) on 0 ≤ w ≤ 1 from the Taylor polynomial with the explicit remainder. -/
theorem kgrid_expneg (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4 ≤ exp (-w) := by
  have hb := Real.exp_bound (x := -w) (by rw [abs_neg, abs_of_nonneg hw0]; exact hw1)
    (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  rw [abs_of_nonneg hw0] at hb
  have h := (abs_le.mp hb).1
  norm_num at h
  nlinarith

/-- Lower bound for exp (-1) from exp 1 < 2.7182818286. -/
theorem kgrid_c : 0.07861414 ≤ (1629 / 7623 : ℝ) * exp (-1) := by
  have he := exp_one_lt_d9
  have h1 : exp (-1) = (exp 1)⁻¹ := by rw [exp_neg]
  have hp := exp_pos 1
  have : (0.36787944 : ℝ) ≤ exp (-1) := by
    rw [h1, le_inv_comm₀ (by norm_num) hp]
    linarith
  nlinarith

/-- Core inequality of the grid: with y = y0 + w, the target after multiplying out exp (-2). -/
theorem kgrid_core (y0 w κ a c : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hκ : 0 ≤ κ) (_ha0 : 0 ≤ a)
    (hy0 : 0 ≤ y0)
    (ha : a ≤ exp (-y0)) (hc : c ≤ (1629 / 7623 : ℝ) * exp (-1))
    (hpoly : (2 - (y0 + w) - c) ≤ κ * (2 + y0 + w) * a *
      (1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4)) :
    2 - (y0 + w) - (1629 / 7623 : ℝ) * exp (-1) ≤ κ * (2 + (y0 + w)) * exp (-(y0 + w)) := by
  have h1 := kgrid_expneg w hw0 hw1
  have h2 : exp (-(y0 + w)) = exp (-y0) * exp (-w) := by rw [← exp_add]; ring_nf
  have h3 : a * (1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4) ≤ exp (-y0) * exp (-w) := by
    have hp : 0 ≤ 1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4 := by
      nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hw1), pow_nonneg hw0 3, pow_nonneg hw0 4,
        mul_nonneg (pow_nonneg hw0 2) (sub_nonneg.mpr hw1),
        mul_nonneg (pow_nonneg hw0 3) (sub_nonneg.mpr hw1)]
    exact mul_le_mul ha h1 hp (exp_pos _).le
  have h4 : 0 ≤ κ * (2 + (y0 + w)) := by positivity
  rw [h2]
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  nlinarith

/-- Polynomial inequalities, one per grid point. -/
theorem kgrid_poly1 (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 0.2) :
    (2 - (0.2 + w) - 0.07861414) ≤ 0.9557 * (2 + 0.2 + w) * 0.81873075 *
      (1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5,
    mul_nonneg (pow_nonneg h0 2) (sub_nonneg.mpr h1), mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1),
    mul_nonneg (pow_nonneg h0 4) (sub_nonneg.mpr h1)]

/-- Numeric lower bound for exp (-0.2). -/
theorem kgrid_exp1 : 0.81873075 ≤ exp (-0.2) := by
  have hb := Real.exp_bound (x := -0.2) (by rw [abs_neg]; norm_num) (n := 12) (by norm_num)
  have h := (abs_le.mp hb).1
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

theorem kgrid_poly2 (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 0.2) :
    (2 - (0.4 + w) - 0.07861414) ≤ 0.9457 * (2 + 0.4 + w) * 0.67032004 *
      (1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5,
    mul_nonneg (pow_nonneg h0 2) (sub_nonneg.mpr h1), mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1),
    mul_nonneg (pow_nonneg h0 4) (sub_nonneg.mpr h1)]

/-- Numeric lower bound for exp (-0.4). -/
theorem kgrid_exp2 : 0.67032004 ≤ exp (-0.4) := by
  have hb := Real.exp_bound (x := -0.4) (by rw [abs_neg]; norm_num) (n := 12) (by norm_num)
  have h := (abs_le.mp hb).1
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

theorem kgrid_poly3 (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 0.2) :
    (2 - (0.6 + w) - 0.07861414) ≤ 0.9261 * (2 + 0.6 + w) * 0.54881163 *
      (1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5,
    mul_nonneg (pow_nonneg h0 2) (sub_nonneg.mpr h1), mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1),
    mul_nonneg (pow_nonneg h0 4) (sub_nonneg.mpr h1)]

/-- Numeric lower bound for exp (-0.6). -/
theorem kgrid_exp3 : 0.54881163 ≤ exp (-0.6) := by
  have hb := Real.exp_bound (x := -0.6) (by rw [abs_neg]; norm_num) (n := 12) (by norm_num)
  have h := (abs_le.mp hb).1
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

theorem kgrid_poly4 (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 0.2) :
    (2 - (0.8 + w) - 0.07861414) ≤ 0.8914 * (2 + 0.8 + w) * 0.44932896 *
      (1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5,
    mul_nonneg (pow_nonneg h0 2) (sub_nonneg.mpr h1), mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1),
    mul_nonneg (pow_nonneg h0 4) (sub_nonneg.mpr h1)]

/-- Numeric lower bound for exp (-0.8). -/
theorem kgrid_exp4 : 0.44932896 ≤ exp (-0.8) := by
  have hb := Real.exp_bound (x := -0.8) (by rw [abs_neg]; norm_num) (n := 12) (by norm_num)
  have h := (abs_le.mp hb).1
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

/-- PROVED, burst-20261209 S6-01: BJS Lemma 10 display 25 for s0 in 2, 2.2, 2.4, 2.6, 2.8 on the window
s0 ≤ s ≤ s0 + 0.2, H(s) ≤ κ_(s0) s h(s) with H = bjsH306. From small_h25 and H3_h25 the claim is
the real inequality exp y * (2 - y - (1629 / 7623) exp (-1)) ≤ κ (2 + y) for y = s - 2, which
decreases in y: the derivative of exp y (c - y) / (2 + y) is exp y times a negative quadratic.
The proof uses Taylor bounds of exp on [0, 1] and one polynomial inequality per grid point. -/
theorem leaf306_kappa_grid_tp (s0 κ s : ℝ)
    (hk : (s0 = 2 ∧ κ = 0.9607) ∨ (s0 = 2.2 ∧ κ = 0.9557) ∨ (s0 = 2.4 ∧ κ = 0.9457) ∨
      (s0 = 2.6 ∧ κ = 0.9261) ∨ (s0 = 2.8 ∧ κ = 0.8914))
    (hs : s0 ≤ s) (hs' : s ≤ s0 + 0.2) :
    bjsH306 s ≤ κ * s * LeanLab.ChenExplicit.hSieve s := by
  -- reduction: it suffices to give the bound 2 - y - c' ≤ κ (2 + y) exp (-y), y = s - 2
  have key : ∀ (y0 : ℝ) (a : ℝ), 0 ≤ y0 → 0 ≤ a → a ≤ exp (-y0) →
      (∀ w : ℝ, 0 ≤ w → w ≤ 0.2 → (2 - (y0 + w) - 0.07861414) ≤ κ * (2 + y0 + w) * a *
        (1 - w + w ^ 2 / 2 - w ^ 3 / 6 - 5 / 96 * w ^ 4)) → 0 ≤ κ →
      s0 = 2 + y0 → 2.8 ≥ s0 → 
      bjsH306 s ≤ κ * s * LeanLab.ChenExplicit.hSieve s := by
    intro y0 a hy0 ha0 ha hpoly hκ hs0 hs08
    have hs2 : 2 ≤ s := by linarith
    have hs3 : s ≤ 3 := by linarith
    have hH := H3_h25
    have h23 : exp (-2) = exp (-3) * exp 1 := by rw [← exp_add]; norm_num
    have hes : exp (-s) = exp (-2) * exp (-(s - 2)) := by rw [← exp_add]; ring_nf
    have hhs : LeanLab.ChenExplicit.hSieve s = exp (-s) := by
      simp only [LeanLab.ChenExplicit.hSieve]
      split_ifs with h
      · rw [show s = 2 by linarith]
      · rfl
    have hcore := kgrid_core y0 (s - s0) κ a 0.07861414 (by linarith) (by linarith) hκ ha0 hy0 ha
      kgrid_c (hpoly (s - s0) (by linarith) (by linarith))
    have hy : y0 + (s - s0) = s - 2 := by linarith
    rw [hy] at hcore
    rw [small_h25 s hs2 hs3, hhs, hes]
    have e2 := exp_pos (-2)
    have hm := mul_le_mul_of_nonneg_left hcore e2.le
    have h3e : exp (-3) = exp (-2) * exp (-1) := by rw [← exp_add]; norm_num
    have hH' : bjsH306 3 ≤ exp (-2) * (1 - (1629 / 7623 : ℝ) * exp (-1)) := by
      rw [h3e] at hH; nlinarith
    nlinarith
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    exact leaf306_lemma10_25 s hs
  · exact key 0.2 0.81873075 (by norm_num) (by norm_num) kgrid_exp1
      (by subst h2; exact kgrid_poly1) (by rw [h2]; norm_num) (by rw [h1]; norm_num) (by rw [h1]; norm_num)
  · exact key 0.4 0.67032004 (by norm_num) (by norm_num) kgrid_exp2
      (by subst h2; exact kgrid_poly2) (by rw [h2]; norm_num) (by rw [h1]; norm_num) (by rw [h1]; norm_num)
  · exact key 0.6 0.54881163 (by norm_num) (by norm_num) kgrid_exp3
      (by subst h2; exact kgrid_poly3) (by rw [h2]; norm_num) (by rw [h1]; norm_num) (by rw [h1]; norm_num)
  · exact key 0.8 0.44932896 (by norm_num) (by norm_num) kgrid_exp4
      (by subst h2; exact kgrid_poly4) (by rw [h2]; norm_num) (by rw [h1]; norm_num) (by rw [h1])

#print axioms leaf306_kappa_grid_tp

end LeanLab.Cai2002
