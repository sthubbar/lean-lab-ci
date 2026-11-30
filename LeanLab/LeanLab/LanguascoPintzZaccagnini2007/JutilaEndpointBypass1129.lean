import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_huxley_jutila1129

/-!
Bypass of the endpoint `α = 4/5` of Jutila 1977, Math. Scand. 41, page 46, display 1.8, on the
route to the density sentence of P0045, journal page 774, the sentence following display 8.

P0045 uses Jutila's display 1.8 only at `α = 1 - H / log X`. Raising the existential threshold
from `X ≥ exp (5 H)` to `X ≥ exp (6 H)` keeps `α ≥ 5/6`, so only the range `5/6 ≤ α ≤ 1` of the
display is needed. On that range the display follows from

* Huxley and Jutila 1977, Acta Arith. 32, page 297 display 1.2 with page 298 line 1, through
  `far_range_above1129` at `η = 1/30`, since `4/5 + 1/30 = 5/6`;
* the two near one statements of Jutila's section 3, pages 51 to 54.

The endpoint statement `leaf_jutila_far_range_endpoint1129`, which Jutila's reference 6 does not
print, is not used, and neither is the Huxley 1972 statement. The closing command of this file
walks the dependency graph and prints every declaration under `jutilaStatement481_bypass1129`
whose own proof term contains `sorryAx`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977, Math. Scand. 41, page 46, display 1.8, restricted to `5/6 ≤ α ≤ 1`: same
shape and same uniformity as `JutilaTheorem18_481`, the constant depending on `ε` only.
From Huxley and Jutila 1977 display 1.2 through `far_range_above1129` at `η = 1/30` for
`α < 1 - ε`, and from Jutila's section 3, pages 51 to 54, for `α ≥ 1 - ε`. For `ε ≥ 1/5` the
far range is empty since `1 - ε ≤ 4/5 < 5/6`. No `sorry` in this proof. -/
theorem jutilaTheorem18_from56_1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  have far : ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
    by_cases hε1 : ε < 1 / 5
    · obtain ⟨C, hC, h⟩ := far_range_above1129 ε (1 / 30) hε hε1 (by norm_num)
      exact ⟨C, hC, fun α T Q hα hαε hT F hF => h α T Q (by linarith) hαε hT F hF⟩
    · refine ⟨0, le_rfl, ?_⟩
      intro α T Q hα hαε
      exfalso
      linarith
  obtain ⟨C1, hC1, h1⟩ := far
  obtain ⟨C2, hC2, h2⟩ := leaf_jutila_zeta_near_one1129 ε hε
  obtain ⟨C3, hC3, h3⟩ := leaf_jutila_nonprincipal_near_one1129 ε hε
  refine ⟨C1 + (C2 + C3), by positivity, ?_⟩
  intro α T Q hα hα1 hT F hF
  have hα45 : (4 : ℝ) / 5 ≤ α := by linarith
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_nonneg (by positivity) _
  by_cases hfar : α < 1 - ε
  · have a := h1 α T Q hα hfar hT F hF
    nlinarith
  · rw [not_lt] at hfar
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z.1 = 1)]
    have a := h2 α T Q hα45 hfar hα1 hT (F.filter (fun z => z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    have b := h3 α T Q hα45 hfar hα1 hT (F.filter (fun z => ¬ z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    nlinarith

/-- P0045 journal page 774, the sentence following display 8, derived from Jutila 1977
page 46 display 1.8 on the range `5/6 ≤ α ≤ 1` only, at `ε = 1/2`, `α = 1 - H / log X`,
`Q = P`. The cutoff `X ≥ exp (6 H)` gives `α ≥ 5/6`; the threshold is existential in
`JutilaStatement481`. The proof follows `jutilaStatement481_of_theorem18`.
CONDITIONAL ON `leaf_huxley_jutila1977_display12_1129`, `leaf_jutila_zeta_near_one1129` and
`leaf_jutila_nonprincipal_near_one1129`. No `sorry` in this proof. -/
theorem jutilaStatement481_bypass1129 : JutilaStatement481 := by
  obtain ⟨C, hC, hJ⟩ := jutilaTheorem18_from56_1129 (1 / 2) (by norm_num)
  apply jutila_of_rectangle_density481
  refine ⟨C, hC, fun H T hH hT => ?_⟩
  refine ⟨max 2 ⌈Real.exp (6 * H)⌉₊, fun X hX P _ _ F hF => ?_⟩
  have hX2 : 2 ≤ X := le_of_max_le_left hX
  have hXc : ⌈Real.exp (6 * H)⌉₊ ≤ X := le_of_max_le_right hX
  have hXe : Real.exp (6 * H) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hXc)
  have hlog : 6 * H ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hXe
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log X := by linarith
  have hq0 : 0 ≤ H / Real.log X := div_nonneg (by linarith) hlogpos.le
  have hq1 : H / Real.log X ≤ 1 / 6 := by
    rw [div_le_iff₀ hlogpos]; linarith
  have key := hJ (1 - H / Real.log X) T P (by linarith) (by linarith) hT F
    (fun z hz => zeroBox_subset_jutilaRect481 X H T P (hF z hz))
  have hexp : (2 + 1 / 2 : ℝ) * (1 - (1 - H / Real.log X)) = (5 / 2 : ℝ) * H / Real.log X := by
    ring
  rwa [hexp] at key

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutilaTheorem18_from56_1129
#print axioms LeanLab.LPZ2007.jutilaStatement481_bypass1129

open Lean Elab Command in
/-- Dependency walk: every declaration reachable from the given one, through types and proof
terms, whose own type or proof term mentions `sorryAx` directly. -/
elab "#sorry_leaves1129 " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut leaves : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      used := used ++ v.getUsedConstants
    if used.contains ``sorryAx then leaves := leaves.push n
    for u in used do
      if !seen.contains u then todo := todo.push u
  let sorted := leaves.qsort (fun a b => a.toString < b.toString)
  logInfo m!"SORRY LEAVES under {root}: {sorted.size} : {sorted.toList}; visited {seen.size} declarations"

#sorry_leaves1129 LeanLab.LPZ2007.jutilaStatement481_bypass1129
#sorry_leaves1129 LeanLab.LPZ2007.jutilaTheorem18_from56_1129
#sorry_leaves1129 LeanLab.LPZ2007.jutilaStatement481_split1129
