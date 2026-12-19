/-
SPLIT of `section5_weights_coprime` for FREE-nv-8 task10702.

The lower and upper short weights are constructed separately. Each construction supplies
its density bound, its right conditions, its one-sided prime sandwich and its coprimality
support. The assembly takes the maxima of the thresholds, combines the two one-sided
sandwiches and obtains the density ordering from the resulting two-sided sandwich.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Theorem1CoprimeTwinS72

namespace LeanLab.BHP1997.DecompC165b.CoprimeTwinS72

open Classical Complex Decomp132 DecompC165b
open LeanLab.BHP1997.Theorem1CoprimeTwinS72
open LeanLab.BHP1997.S130CoprimeWeights

/-- LEAF: The lower Section 5 construction supplies one weight below the prime weight,
with density strictly above 0.05, the required right conditions and coprimality support.
This isolates the lower-weight estimate before comparison with any upper weight. -/
theorem leaf_f10702_lower_short_weight_coprime
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ∃ B0 η : ℝ, 0 < η ∧ ∀ B ε : ℝ, B0 ≤ B → 0 < ε → ε < η →
      ∃ (v0 : ℝ) (b0 : ℝ → ℕ → ℝ),
        0.05 < v0 ∧ RightConditions ε B v0 b0 ∧
        (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ m ∈ rightInterval ε x, b0 x m ≤ primeWeight m) ∧
        CoprimeSupport ε (fun x m => (b0 x m : ℂ)) := by
  exact lower_short_weight_coprime h4 h9

/-- LEAF: The upper Section 5 construction supplies one weight above the prime weight,
with density strictly below 2.2, the required right conditions and coprimality support.
This isolates the upper-weight estimate before comparison with any lower weight. -/
theorem leaf_f10702_upper_short_weight_coprime
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ∃ B0 η : ℝ, 0 < η ∧ ∀ B ε : ℝ, B0 ≤ B → 0 < ε → ε < η →
      ∃ (v1 : ℝ) (b1 : ℝ → ℕ → ℝ),
        v1 < 2.2 ∧ RightConditions ε B v1 b1 ∧
        (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ m ∈ rightInterval ε x, primeWeight m ≤ b1 x m) ∧
        CoprimeSupport ε (fun x m => (b1 x m : ℂ)) := by
  exact upper_short_weight_coprime h4 h9

/-- The lower and upper constructions combine through their common prime sandwich. -/
theorem section5_weights_coprime_F10702 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) : ∃ B0 η : ℝ, 0 < η ∧ ∀ B ε : ℝ, B0 ≤ B → 0 < ε → ε < η → ∃ (v0 v1 : ℝ) (b0 b1 : ℝ → ℕ → ℝ), 0.05 < v0 ∧ v0 ≤ v1 ∧ v1 < 2.2 ∧ RightConditions ε B v0 b0 ∧ RightConditions ε B v1 b1 ∧ (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b0 x m ≤ primeWeight m ∧ primeWeight m ≤ b1 x m) ∧ CoprimeSupport ε (fun x m => (b0 x m : ℂ)) ∧ CoprimeSupport ε (fun x m => (b1 x m : ℂ)) := by
  obtain ⟨B0, η0, hη0, h0⟩ := leaf_f10702_lower_short_weight_coprime h4 h9
  obtain ⟨B1, η1, hη1, h1⟩ := leaf_f10702_upper_short_weight_coprime h4 h9
  refine ⟨max B0 B1, min η0 η1, lt_min hη0 hη1, ?_⟩
  intro B ε hB hε hεη
  obtain ⟨v0, b0, hv0, hb0, ⟨X0, hs0⟩, hc0⟩ := h0 B ε
    (le_trans (le_max_left _ _) hB) hε (lt_of_lt_of_le hεη (min_le_left _ _))
  obtain ⟨v1, b1, hv1, hb1, ⟨X1, hs1⟩, hc1⟩ := h1 B ε
    (le_trans (le_max_right _ _) hB) hε (lt_of_lt_of_le hεη (min_le_right _ _))
  have hsand : ∀ x : ℝ, max X0 X1 ≤ x → ∀ m ∈ rightInterval ε x,
      b0 x m ≤ primeWeight m ∧ primeWeight m ≤ b1 x m := fun x hx m hm =>
    ⟨hs0 x (le_trans (le_max_left _ _) hx) m hm,
      hs1 x (le_trans (le_max_right _ _) hx) m hm⟩
  have hmono : v0 ≤ v1 := right_density_mono hε hb0 hb1
    ⟨max X0 X1, fun x hx m hm => (hsand x hx m hm).1.trans (hsand x hx m hm).2⟩
  exact ⟨v0, v1, b0, b1, hv0, hmono, hv1, hb0, hb1, ⟨max X0 X1, hsand⟩, hc0, hc1⟩

end LeanLab.BHP1997.DecompC165b.CoprimeTwinS72
