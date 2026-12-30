import LeanLab.Pintz2021.DecompJ803

/-!
The leaf `LeanLab.Pintz2021.DecompJ803.leaf_main_term_bound_exists_C_2` is false as stated:
its constant `C` is an argument of the theorem rather than an existential.  Taking `C = -1`
at `ε = ε0 = c = H0 = X0 = H = 0`, `X = 4`, `P0 = P = 1`, `m = 1` and the singular series of
`leaf_singular_series_converges_2 0 4 1`, the right hand side is
`- (Sing 1 * 4 * exp 0 + 4 ^ 1) < 0` while the left hand side is a norm.
-/

namespace LeanLab.Pintz2021.DecompJ803FalseC

open Filter Topology Real Complex
open LeanLab.Pintz2021.State1581 LeanLab.Pintz2021.DecompJ281 LeanLab.Pintz2021.DecompJ803

private theorem instance_converges_j4n9 :
    ∃ Sg' : ExcPair → ExcPair → ℕ → ℂ,
      ∀ z ∈ excSet 0 (Real.sqrt 4) 1 4, ∀ w ∈ excSet 0 (Real.sqrt 4) 1 4,
        ∀ m : ℕ, 0 < m →
          Tendsto (singPartialPrime z w m) atTop (𝓝 (Sg' z w m)) :=
  leaf_singular_series_converges_2 0 4 1

private theorem instance_hyp_j4n9 : Thm1Hyp_v2 0 0 0 0 4 1 := by
  refine ⟨le_rfl, ?_, by norm_num, le_rfl, ?_⟩
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  · exact Real.one_le_rpow (by norm_num) (by norm_num)

/-- The negation of `leaf_main_term_bound_exists_C_2`. -/
theorem not_leaf_main_term_bound_exists_C_2 :
    ¬ (type_of% @LeanLab.Pintz2021.DecompJ803.leaf_main_term_bound_exists_C_2) := by
  intro h
  obtain ⟨Sg', hSg⟩ := instance_converges_j4n9
  have hbound := h 0 0 0 0 (-1) 0 0 4 1 1 Sg' instance_hyp_j4n9 (by simp) le_rfl
    hSg 1 (by norm_num) one_pos
  have hS : 0 < Sing 1 := LeanLab.Pintz2021.Applications.Sing_pos 1
  have hn := norm_nonneg
    (R1majPrime 0 4 1 1 - mainTermPrime (excSet 0 (Real.sqrt 4) 1 4) Sg' 0 4 1)
  have he : (0 : ℝ) < Real.exp (-(0 * 0)) := Real.exp_pos _
  have hr : (0 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) - 0) := by positivity
  nlinarith [mul_pos (mul_pos hS (by norm_num : (0 : ℝ) < 4)) he]

end LeanLab.Pintz2021.DecompJ803FalseC
