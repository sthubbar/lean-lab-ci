/-
Route frontier, Lemma 29 part: P0069 Baker Harman Pintz 1997, page 43 Lemma 29 and page 52
display 5.18, re-run with the true frontier as HYPOTHESES. CLOUD S5 burst fable-20261129, unit
route-frontier. See the header of Fable1129RouteFrontier.lean for the whole plan.

`leaf_lemma29_of_frontier` is the body of `Prep1121LowExc.leaf_lemma29_split` with the sorried
`Prep1121LowExc.leaf_char_nonprincipal` replaced by the PROVED
`S64LowExcCharNP.leaf_char_nonprincipal_of_leaves` and the sorried
`Prep1121LowExc.leaf_char_principal` replaced by the hypothesis `hF29`.
`leaf_518_of_frontier` is the body of `DQLowerExceptionalMeanSquare.leaf_518` with the three
sorried callees replaced. No admitted step, no new definition, no LEAF.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DQLowerExceptionalMeanSquareDecisions
import LeanLab.BHP1997.S64LowExcCharNonprincipal

namespace LeanLab.BHP1997.Fable1129RouteFrontier
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators
open MeasureTheory

/-! ### Lemma 29 and display 5.18 -/

section Lemma29
open LeanLab.BHP1997.Prep1121LowExc

/-- P0069 page 43, Lemma 29: the statement of `DQLeaf518Split.leaf_lemma29`, from the
principal case `hF29` and the PROVED nonprincipal case
`S64LowExcCharNP.leaf_char_nonprincipal_of_leaves`. Body of
`Prep1121LowExc.leaf_lemma29_split`. -/
theorem leaf_lemma29_of_frontier
    (hF29 : type_of% @Prep1121LowExc.leaf_char_principal) :
    type_of% @DQLeaf518Split.leaf_lemma29 := by
  intro b ε B hε hb E h51 h52 A hA
  obtain ⟨K1, hK1, C1, hC1⟩ := S64LowExcCharNP.leaf_char_nonprincipal_of_leaves b hε hb
  obtain ⟨K2, hK2, C2, hC2⟩ := hF29 b hε hb
  obtain ⟨C3, hC3⟩ := h51 A hA A hA
  obtain ⟨C4, hC4⟩ := h52 A hA
  obtain ⟨C5, hC5⟩ := leaf_error_arith hε A hA (K1 + K2) (add_nonneg hK1 hK2)
  refine ⟨max (max (max C1 C2) (max C3 C4)) (max C5 (max (K1 * C3 + K2 * C4 + 1) 1)),
    fun x hx q hq1 hqQ z hz1 hz2 => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hx
  have hx4 : C4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hx
  have hx5 : C5 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hDM : K1 * C3 + K2 * C4 + 1 ≤
      max (max (max C1 C2) (max C3 C4)) (max C5 (max (K1 * C3 + K2 * C4 + 1) 1)) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hxone : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := by
    have : 1 ≤ sieveQ ε x := le_trans hq1 hqQ
    exact_mod_cast this
  have hP : 0 < (q : ℝ) * sieveQ ε x := by positivity
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hxone) _
  have hE : 0 ≤ x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) :=
    mul_nonneg hY.le (Real.rpow_nonneg hY.le _)
  have hid := y_sq_mul_div_T2_sq hY hP
  -- the integrand is nonnegative
  have hnn : ∀ χ : DirichletCharacter ℂ q, 0 ≤
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (b x m : ℂ) * χ (m : ZMod q)) -
          Thm2.delta χ * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 :=
    fun χ => intervalIntegral.integral_nonneg (by linarith) (fun y _ => by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q) (· ≠ 1)]
  -- the characters `χ ≠ χ0`, display 5.3 and 5.1
  have a1 := Finset.sum_le_sum
    (s := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1))
    (fun χ hχ => hC1 x hx1 q hq1 hqQ z hz1 hz2 χ (Finset.mem_filter.mp hχ).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at a1
  have a2 := mul_le_mul_of_nonneg_left (hC3 x hx3 q hq1 hqQ)
    (mul_nonneg hK1 (sq_nonneg (x ^ (11 / 20 + ε))))
  have hcard : ((((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
      (· ≠ 1)).card : ℝ) ≤ q :=
    le_trans (by exact_mod_cast Finset.card_le_univ _) (leaf_card_le q hq1)
  have a5 := mul_le_mul_of_nonneg_right hcard (mul_nonneg hK1 hE)
  -- the principal character, display 5.4 and 5.2
  have hsub : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
      (fun χ => ¬ χ ≠ 1) ⊆ {1} := by
    intro χ hχ
    have := (Finset.mem_filter.mp hχ).2
    push_neg at this
    simp [this]
  have a3 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun χ _ _ => hnn χ)
  rw [Finset.sum_singleton] at a3
  have a3' := hC2 x hx2 q hq1 hqQ z hz1 hz2
  have a4 := mul_le_mul_of_nonneg_left (hC4 x hx4 q hq1 hqQ)
    (mul_nonneg hK2 (sq_nonneg (x ^ (11 / 20 + ε))))
  have a6 := hC5 x hx5 q hq1 hqQ
  have a7 := mul_le_mul_of_nonneg_right hDM
    (mul_nonneg (mul_nonneg (sq_nonneg ((q : ℝ) * sieveQ ε x)) hY.le) hL)
  have e1 : (x ^ (11 / 20 + ε)) ^ 2 * (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x)) ^ 2) =
      ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) := hid
  have e2 : ∀ K C : ℝ, K * (x ^ (11 / 20 + ε)) ^ 2 * (C * (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x)) ^ 2) * Real.log x ^ (-A)) =
      K * C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    intro K C
    rw [← e1]; ring
  rw [e2] at a2 a4
  have t1 := add_le_add a1 (a3.trans a3')
  refine t1.trans ?_
  have a8 : 0 ≤ (q : ℝ) * (K2 * (x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ))) :=
    mul_nonneg (by linarith) (mul_nonneg hK2 hE)
  have a9 : 0 ≤ K1 * (x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ)) :=
    mul_nonneg hK1 hE
  linarith [a2, a4, a5, a6, a7, a8, a9]

end Lemma29

/-- P0069 page 52 display 5.18, "Lemma 29 yields (5.18)": the statement of
`DQLowerExceptionalMeanSquare.leaf_518`. Body of that theorem. -/
theorem leaf_518_of_frontier
    (hF51 : type_of% @DQLeaf518Split.leaf_518_E_M0)
    (hF52 : type_of% @DQLeaf518Split.leaf_518_M1)
    (hF29 : type_of% @Prep1121LowExc.leaf_char_principal) :
    type_of% @DQLowerExceptionalMeanSquare.leaf_518 := by
  intro h4 h9 ω hω hz ε hε hε8
  -- Burst 2026-11-20b, U3a: SPLIT into `DQLeaf518Split`, "Lemma 29 yields (5.18)".
  obtain ⟨E, hE⟩ := hF51 h4 h9 ω hω hz hε hε8
  have h29 := leaf_lemma29_of_frontier hF29 (lowerShortWeight ω ε) (B := 4) hε
    (lowerShortWeight_divisor_bound ω ε (le_refl 4)) E
    (fun A hA A' hA' => by
      obtain ⟨C, hC⟩ := hE A hA A' hA'
      exact ⟨C, fun x hx q hq1 hqQ => (hC x hx q hq1 hqQ).2⟩)
    (hF52 h4 h9 ω hω hz hε hε8)
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA A hA
  obtain ⟨C2, hC2⟩ := h29 A hA
  refine ⟨max (max C1 C2) 1, fun x hx q hq1 hqQ => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hM1 : C1 ≤ max (max C1 C2) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : C2 ≤ max (max C1 C2) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hL : ∀ r : ℝ, 0 ≤ Real.log x ^ r := fun r => Real.rpow_nonneg (Real.log_nonneg hx3) r
  refine ⟨?_, fun z hz1 hz2 => ⟨fun χ => ?_, ?_⟩⟩
  · refine ((hC1 x hx1 q hq1 hqQ).1).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg (Nat.cast_nonneg q) _)) (hL _)
  · have hz0 : 0 ≤ z := le_trans (div_nonneg (by positivity) (by positivity)) hz1
    unfold perronW lowerG perronT0
    exact DQLeaf518Split.leaf_lemma29_integrable (lowerShortWeight ω ε) ε x hx3 q χ z hz0
  · unfold perronW lowerG perronT0
    refine (hC2 x hx2 q hq1 hqQ z hz1 hz2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM2 (by positivity)) hY.le) (hL _)

end LeanLab.BHP1997.Fable1129RouteFrontier
