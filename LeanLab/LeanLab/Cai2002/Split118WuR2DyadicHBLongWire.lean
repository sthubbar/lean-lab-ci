/-
Wiring of the split of `leaf_wu_hb_S_long_variable`, Split118WuR2DyadicHBS.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 121. ROUTE BURST burst-20261212, session S2,
KEEP GOING on target Cai2002, branch claude/Cai2002-S2-b1212-p2, stacked on
claude/Cai2002-S2-b1212. See notes/burst-20261212/Cai2002-S2-b1212-p2.md.

* PROVED `wu_hb_S_long_variable_of_parts`: the exact statement of `leaf_wu_hb_S_long_variable`
  from `wu_hb_S_long_pointwise`, the Polya-Vinogradov bound of S_j when the long variable is among
  the first j, `wu_hb_long_vacuous`, the long variable is never among the last j + 1, and
  `wu_hb_long_assembly`, the sum over f and chi of the pointwise bound.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBS
import LeanLab.Cai2002.Split118WuR2DyadicHBLongPt
import LeanLab.Cai2002.Split118WuR2DyadicHBLongVac
import LeanLab.Cai2002.Split118WuR2DyadicHBLongAsm

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- Wu 1993 page 121, the case of a long variable of relation 3.11: the exact statement of
`leaf_wu_hb_S_long_variable` from the pointwise Polya-Vinogradov bound, the position of the long
variable and the sum over f and chi. B0 = r0 = 1. -/
theorem wu_hb_S_long_variable_of_parts : type_of% leaf_wu_hb_S_long_variable := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA lam hlam
  obtain ⟨C, hC, Hpt⟩ := wu_hb_S_long_pointwise
  obtain ⟨K, hK, x1, hx1, Hasm⟩ := wu_hb_long_assembly θ ε A lam C hε hθ hθ1 hA hlam hC
  obtain ⟨x2, hx2, Hvac⟩ := wu_hb_long_vacuous θ ε (6 * A + lam + 68) hε hθ hθ1
  refine ⟨1, one_pos, 1, one_pos, fun B hB r hr => ⟨K, hK, max x1 x2, ?_⟩⟩
  intro x hx g hg M H Z hMHZ Q' hQ1 hQ2 jl hjl j hj i hk
  have hxa : x1 ≤ x := (le_max_left _ _).trans hx
  have hxb : x2 ≤ x := (le_max_right _ _).trans hx
  have hx3 : (3 : ℝ) ≤ x := hx1.trans hxa
  have hxpos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    have h3 : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3
    have he : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    have : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hQ'1 : 1 ≤ Q' := (Real.one_le_rpow hlog1 (by linarith)).trans hQ1
  have hT : 0 < x ^ θ / Real.log x ^ (6 * A + lam + 68) :=
    div_pos (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hlogpos _)
  obtain ⟨k, hkT⟩ := hk
  refine Hasm x hxa B (by linarith) Q' hQ'1 hQ2 _ (fun _ _ => norm_nonneg _) ?_
  intro f hf χ hχ
  rw [Finset.mem_filter, Finset.mem_Icc] at hf
  rw [Finset.mem_filter] at hχ
  obtain ⟨_, _, hH0, hHx, hZ0, hZx⟩ := hMHZ f χ
  have hxθ : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      _ = x := Real.rpow_one x
  have hfac : 0 ≤ C * Real.sqrt f * Real.log f * Real.log (2 * x) ^ 2 *
      (x / (x ^ θ / Real.log x ^ (6 * A + lam + 68))) := by
    have hf2 : (2 : ℝ) ≤ f := by exact_mod_cast hf.1.1
    have : 0 < Real.log (f : ℝ) := Real.log_pos (by linarith)
    positivity
  rcases Hvac x hxb (fun l => if l.Coprime (M f χ) ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊
      then g l else 0) χ (Z f χ) (H f χ) jl hjl j hj i k hkT with hlt | hz
  · have hNk : 1 ≤ wuBoxN j jl i k := by
      unfold wuBoxN
      split_ifs <;> exact one_le_pow₀ (by norm_num)
    have hg' : ∀ n, |(fun l => if l.Coprime (M f χ) ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊
        then g l else 0) n| ≤ 1 := by
      intro n; dsimp only; split_ifs
      · exact hg n
      · simp
    have hp := Hpt x hx3 ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) _ hg' f hf.1.1 χ hχ.2 (Z f χ) (H f χ)
      hZ0 hZx hH0 (hHx.trans hxθ) j hj (wuBoxN j jl i) (fun k => by
        unfold wuBoxN; split_ifs <;> exact one_le_pow₀ (by norm_num)) k hlt
    refine hp.trans ?_
    have hdiv : x / wuBoxN j jl i k ≤ x / (x ^ θ / Real.log x ^ (6 * A + lam + 68)) :=
      div_le_div_of_nonneg_left hxpos.le hT hkT
    have hf2 : (2 : ℝ) ≤ f := by exact_mod_cast hf.1.1
    have hlf : 0 < Real.log (f : ℝ) := Real.log_pos (by linarith)
    have hpre : 0 ≤ C * Real.sqrt f * Real.log f * Real.log (2 * x) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hdiv hpre
  · rw [hz, norm_zero]; exact hfac

#print axioms wu_hb_S_long_variable_of_parts

end LeanLab.Cai2002
