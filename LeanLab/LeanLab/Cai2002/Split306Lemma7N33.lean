/-
Reduction of the n = 33 candidate counterexample to BJS display 18 to one numerical input.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split1122bLemma7

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The right side of display 18 at n = 33, s = 1001 / 1000, with the printed Table 2 value
c_33 = 0.69, is 2 * 0.69 ^ 32, which is below 1.398e-5. BJS Lemma 7, Table 2, page 7. -/
theorem lemma7_rhs_n33_lt_tp306 :
    2 * exp 2 * bjsC306 33 ^ (33 - 1) *
        LeanLab.ChenExplicit.hSieve (1 + (((0 : ℕ) : ℝ) + 1) / 1000) < 1.398e-5 := by
  have h1 : LeanLab.ChenExplicit.hSieve (1 + (((0 : ℕ) : ℝ) + 1) / 1000) = exp (-2) := by
    have := hSieve_at_1001_1122
    simpa using this
  rw [h1, bjsC306_at_33_1122]
  have h2 : 2 * exp 2 * (0.69 : ℝ) ^ (33 - 1) * exp (-2) = 2 * (0.69 : ℝ) ^ 32 := by
    have : exp 2 * exp (-2) = 1 := by rw [← Real.exp_add]; simp
    calc 2 * exp 2 * (0.69 : ℝ) ^ (33 - 1) * exp (-2)
        = 2 * (0.69 : ℝ) ^ 32 * (exp 2 * exp (-2)) := by ring
      _ = 2 * (0.69 : ℝ) ^ 32 := by rw [this]; ring
  rw [h2]
  norm_num

/-- CONDITIONAL on the cited numerical input f_33(1) at least 1.398e-5, which two independent
float64 computations give as 1.3988505e-5, the statement `lemma7_grid_odd1122` fails at n = 33,
i = 0: this is the candidate counterexample of burst-20261124 S9 reduced to one number. -/
theorem lemma7_grid_odd1122_false_of_lb_tp306 (hlb : 1.398e-5 ≤ bjsF306 33 1) :
    ¬ (bjsF306 33 (1 + (((0 : ℕ) : ℝ)) / 1000) ≤
      2 * exp 2 * bjsC306 33 ^ (33 - 1) *
        LeanLab.ChenExplicit.hSieve (1 + (((0 : ℕ) : ℝ) + 1) / 1000)) := by
  intro h
  have h0 : (1 : ℝ) + (((0 : ℕ) : ℝ)) / 1000 = 1 := by simp
  rw [h0] at h
  have := lemma7_rhs_n33_lt_tp306
  linarith

end LeanLab.Cai2002
