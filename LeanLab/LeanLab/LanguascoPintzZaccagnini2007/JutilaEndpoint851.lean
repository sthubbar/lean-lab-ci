import Lean

/-!
Jutila 1977 page 51 and Huxley and Jutila 1977 pages 297 and 298.
A test of the inference from the strict range to its endpoint.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- A monotone count can have arbitrary mass at 4/5 even if it vanishes
at every threshold strictly above 4/5. The count is an abstract model. -/
theorem jutila_endpoint_jump851 :
    ∃ count : Nat → Rat → Nat,
      (∀ M a b, a ≤ b → count M b ≤ count M a) ∧
      (∀ M a, (4 / 5 : Rat) < a → count M a = 0) ∧
      ¬ ∃ C : Nat, ∀ M, count M (4 / 5) ≤ C := by
  refine ⟨fun M a => if a ≤ (4 / 5 : Rat) then M else 0, ?_, ?_, ?_⟩
  · intro M a b hab
    by_cases hb : b ≤ (4 / 5 : Rat)
    · have ha : a ≤ (4 / 5 : Rat) := Rat.le_trans hab hb
      simp [hb, ha]
    · simp [hb]
  · intro M a ha
    simp [Rat.not_le.mpr ha]
  · rintro ⟨C, hC⟩
    have h := hC (C + 1)
    simp at h
    omega

/-- At modulus bound one, the height-squared estimate permits mass
T^(4/5) at the endpoint. For T = t^50, this outgrows any constant
times T^(21/50), the exponent for epsilon = 1/10 in Jutila's bound. -/
theorem jutila_endpoint_height_loss851 (C : Nat) :
    ∃ t : Nat, 1 ≤ t ∧
      (t ^ 40) ^ 5 = ((t ^ 50) ^ 2) ^ 2 ∧
      C * t ^ 21 < t ^ 40 := by
  let t := C + 1
  have ht : 0 < t := Nat.succ_pos _
  refine ⟨t, ht, ?_, ?_⟩
  · simp only [← Nat.pow_mul]
  · calc
      C * t ^ 21 < t * t ^ 21 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (Nat.pow_pos ht)
      _ = t ^ 22 := (Nat.mul_comm t _).trans (Nat.pow_succ t 21).symm
      _ ≤ t ^ 40 := Nat.pow_le_pow_right ht (by decide)

/-- At alpha = 4/5, take a = 2, b = 2, c = 1 and d = 3 in Huxley
and Jutila display 5.6. If D = N^u for u between two and three, display
5.5 has positive power slack, and all four terms fit the density exponent
before the common small power loss. -/
theorem huxley_jutila_a_two_endpoint851 {u δ : Rat}
    (hlo : 2 ≤ u) (hhi : u ≤ 3) (_hδ : 0 < δ) (hδhi : δ ≤ 1 / 100) :
    (1 + δ) * u + 1 / 30 ≤ 46 / 15 ∧
      4 / 5 ≤ (2 / 5) * u ∧
      -24 / 5 + 2 * u ≤ (2 / 5) * u ∧
      -2 / 5 + u / 2 ≤ (2 / 5) * u ∧
      -42 / 5 + 3 * u ≤ (2 / 5) * u := by
  have hu : 0 ≤ u := by grind
  have hproduct := Rat.mul_le_mul_of_nonneg_right hδhi hu
  grind

/-- At alpha = 4/5, display 5.16 handles a = 3 and display 5.12
handles a at least 4. The second inequality clears the denominator
4 * a - 2 in display 5.12. -/
theorem huxley_jutila_larger_endpoint851 {δ : Rat} (_hδ : 0 < δ)
    (hδhi : δ ≤ 1 / 100) :
    11 / 14 + δ ≤ (4 / 5 : Rat) ∧
      ∀ a : Rat, 4 ≤ a → 3 * a - 1 + δ * (4 * a - 2) ≤ (4 / 5) * (4 * a - 2) := by
  constructor
  · grind
  · intro a ha
    have hdenom : 0 ≤ 4 * a - 2 := by grind
    have hproduct := Rat.mul_le_mul_of_nonneg_right hδhi hdenom
    grind

/-- In the a = 2 case of Huxley and Jutila display 5.6, moving the detector
exponent left of 4/5 by at most eta adds at most 54 eta to the exponent of D.
This is the scalar bound before the common power loss of the theorem. -/
theorem huxley_jutila_a_two_detector_loss851 {u α η : Rat}
    (hlo : 2 ≤ u) (hhi : u ≤ 3) (hα : 4 / 5 - η ≤ α) (hη : 0 ≤ η) :
    4 * (1 - α) ≤ (2 / 5 + 54 * η) * u ∧
      8 * (1 - 2 * α) + 2 * u ≤ (2 / 5 + 54 * η) * u ∧
      14 - 18 * α + u / 2 ≤ (2 / 5 + 54 * η) * u ∧
      6 * (13 - 18 * α) + 3 * u ≤ (2 / 5 + 54 * η) * u := by
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ :=
    huxley_jutila_a_two_endpoint851 hlo hhi (δ := 1 / 100) (by grind) (by grind)
  have hscale : 108 * η ≤ 54 * η * u := by
    have hproduct := Rat.mul_le_mul_of_nonneg_left hlo (show 0 ≤ 54 * η by grind)
    grind
  grind

end LeanLab.LPZ2007
