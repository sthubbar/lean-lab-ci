import LeanLab.Zinoviev1997.Decomp575a

namespace LeanLab.Zinoviev1997.State1546

/-- Zinoviev 1997, p. 338, Lemma 1.3, for primitive characters of conductor at least three.
CONDITIONAL ON `lemma13_explicit_budget` on p. 339. AI wrote this Lean code. -/
theorem s145g_psiChi_grh_low_conductor (hG : LeanLab.DERZ1997.GRH) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ.IsPrimitive) {u : ℝ} (hu : 10 ^ 9 ≤ u)
    (hku : (k : ℝ) ≤ u ^ (0.37 : ℝ)) :
    ‖psiChi χ u‖ ≤ 0.83 * Real.sqrt u * Real.log u ^ 2 := by
  exact lemma13 hG hk χ hχ hu hku

end LeanLab.Zinoviev1997.State1546
