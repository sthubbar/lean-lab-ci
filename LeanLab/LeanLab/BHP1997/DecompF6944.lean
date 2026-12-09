/-
Split of the principal-character mean square in the upper short-interval route.
The target statement is copied into the assembly below. The three leaves separate the
principal window estimate, the Perron truncation error, and the main-term window
estimate. The assembly has no sorry. No existing Lean file is edited.

Repair of 2026-12-08: the 5.23 twin is discharged from the in-tree proved
`route1129_leaf_523`, so only the 5.18 and 5.22 inputs are left open here.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute
import LeanLab.BHP1997.Route1129Leaf518Principal

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

/-- LEAF: The principal-character window estimate. For every positive logarithmic
saving, the mean square over the window heights of the principal-character window
sum minus its Perron term is at most
`C (q Q)^2 Y (log x)^(-A)`. This is the first of the three estimates used by the
assembly. -/
theorem upslack_leaf_518_principal_F6944 :
    type_of% @route1129_leaf_518_principal := by
  sorry

/-- The Perron truncation estimate, twin by `type_of%` of the in-tree `route1129_leaf_523`:
the mean square over the window heights of `W(y,z) - z H(y)` is at most
`C (q Q)^2 Y (log x)^(-A)`. This is the second of the three estimates used by the
assembly. PROVED in the repair of 2026-12-08 directly from `route1129_leaf_523`, which main
proves from `route1129_523_assembly` with no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`, so the 5.23 input is not left open. -/
theorem upslack_leaf_523_F6944 :
    type_of% @route1129_leaf_523 := by
  exact route1129_leaf_523

/-- LEAF: The main-term window estimate. The mean square over the window heights of
`z H(y)` minus the window sum of `v / log Y` is at most
`C (q Q)^2 Y (log x)^(-A)`. This is the third of the three estimates used by the
assembly. -/
theorem upslack_leaf_522_F6944 :
    type_of% @route1129_leaf_522 := by
  sorry

/-- The principal-character mean square follows from the three window estimates.
The statement after the name is copied character for character from the target. -/
theorem upslack_principal_mean_square_F6944
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                (1 : DirichletCharacter ℂ q) (m : ZMod q) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C1, h1⟩ :=
    upslack_leaf_518_principal_F6944 h4 h9 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, h2⟩ := upslack_leaf_523_F6944 hε hε8 v hc hDc A hA
  obtain ⟨C3, h3⟩ :=
    upslack_leaf_522_F6944 h4 h9 hε hε8 v hc hDc hDLip hDpre A hA
  set M := max (max (max C1 C2) C3) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hC1M : C1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC2M : C2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC3M : C3 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨9 * M, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
  obtain ⟨hint1, hb1⟩ := h1 x (by linarith) q hq hqQ z hz1 hz2
  obtain ⟨hint2, hb2⟩ := h2 x (by linarith) q hq hqQ z hz1 hz2
  obtain ⟨hint3, hb3⟩ := h3 x (by linarith) q hq hqQ z hz1 hz2
  simp only [route1129_window_sum_sub]
  set Y := x ^ (11 / 20 + ε) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hR0 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hx1) (-A)
    positivity
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hmain := route1129_mean_square_three
    ({1} : Finset (DirichletCharacter ℂ q)) hab
    (fun χ y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))
    (fun y => route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z)
    (fun y => z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)
    (fun y => ∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))
    (fun χ hχ => by
      rw [Finset.mem_singleton] at hχ
      subst hχ
      simpa only [hd, one_mul] using hint1) hint2 hint3
  simp only [Finset.sum_singleton, hd, one_mul] at hmain ⊢
  have hK9 : 3 * (C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) +
      3 * (C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) +
      3 * (C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) ≤
      9 * M * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
    have e : ∀ c : ℝ, c * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) =
        c * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := fun c => by ring
    rw [e, e, e, e]
    have h1' := mul_le_mul_of_nonneg_right hC1M hR0
    have h2' := mul_le_mul_of_nonneg_right hC2M hR0
    have h3' := mul_le_mul_of_nonneg_right hC3M hR0
    nlinarith
  linarith

#print axioms upslack_principal_mean_square_F6944

end LeanLab.BHP1997.DecompC165d
