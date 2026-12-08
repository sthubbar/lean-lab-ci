/-
Decomposition of `near_sup357_origin_short357` into two restricted modulus ranges and
two elementary estimate steps.  The assembly theorem repeats the requested statement
character for character and uses only the leaves in this file.
-/
import LeanLab.Linnik1951.SPLIT_near_sup357_origin357

namespace LeanLab.Linnik1951

/-- LEAF. Step 1 of 4: the short range estimate for small moduli.  For every modulus
q at most N to the one fourteenth and every nonprincipal character modulo q, the
squared norm of the damped prime sum up to N log N is at most a fixed positive
constant times N over q times log N to the fifth.  This restricts the modulus range
of the full estimate. -/
theorem near_sup357_origin_short_small_q7101 (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑' p : Nat.Primes,
              (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
                χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0)‖ ^ 2 ≤
            C * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := by
  sorry

/-- LEAF. Step 2 of 4: the short range estimate for the remaining moduli.  For every
modulus q above N to the one fourteenth and at most N to the one seventh, and every
nonprincipal character modulo q, the squared norm of the damped prime sum up to
N log N is at most a fixed positive constant times N over q times log N to the fifth.
This restricts the modulus range of the full estimate. -/
theorem near_sup357_origin_short_middle_q7101 (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (N : ℝ) ^ (1 / 14 : ℝ) < (q : ℝ) →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑' p : Nat.Primes,
              (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
                χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0)‖ ^ 2 ≤
            C * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := by
  sorry

/-- LEAF. Step 3 of 4: the weight is nonnegative.  For N at least one and q at least
one, N over q times log N to the fifth is nonnegative.  This sign is needed when the
two modulus-range estimates are combined. -/
theorem near_sup357_origin_weight_nonneg7101 {N : ℕ} (hN : 1 ≤ N) {q : ℕ}
    (hq : 1 ≤ q) :
    (0 : ℝ) ≤ (N : ℝ) / (q : ℝ) * Real.log N ^ 5 := by
  have hNr : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  exact mul_nonneg (div_nonneg hNr hqr.le) (pow_nonneg hlog 5)

/-- LEAF. Step 4 of 4: two estimates with the same nonnegative weight combine by
adding their constants.  If the weight is nonnegative, then the sum of the first
constant times the weight and the second constant times the weight is at most the sum
of the two constants times the weight. -/
theorem near_sup357_origin_absorb7101 (C₁ C₂ W : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hW : 0 ≤ W) :
    C₁ * W + C₂ * W ≤ (C₁ + C₂) * W := by
  nlinarith

/-- Assembly of the requested short range estimate.  Split the modulus range at
N to the one fourteenth, apply the corresponding restricted estimate, and combine the
two constants using the nonnegativity of the weight. -/
theorem near_sup357_origin_short357_F7101 (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑' p : Nat.Primes,
              (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
                χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0)‖ ^ 2 ≤
            C * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := by
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := near_sup357_origin_short_small_q7101 hG
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := near_sup357_origin_short_middle_q7101 hG
  refine ⟨C₁ + C₂, by linarith, max 1 (max N₁ N₂), ?_⟩
  intro N hN q hq hqt χ hχ
  have hN1 : 1 ≤ N :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₁ : N₁ < N :=
    lt_of_le_of_lt (le_max_right _ _) (le_max_right _ _)
  have hN₂ : N₂ < N :=
    lt_of_le_of_lt (le_max_right _ _) (le_max_right _ _)
  have hW : (0 : ℝ) ≤ (N : ℝ) / (q : ℝ) * Real.log N ^ 5 :=
    near_sup357_origin_weight_nonneg7101 hN1 hq
  by_cases hsmall : (q : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ)
  · have h := h₁ N hN₁ q hq hsmall χ hχ
    calc
      ‖∑' p : Nat.Primes,
              (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
                χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0)‖ ^ 2 ≤
          C₁ * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := h
      _ ≤ (C₁ + C₂) * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) :=
        near_sup357_origin_absorb7101 C₁ C₂ _ hC₁.le hC₂.le hW
  · have hmiddle : (N : ℝ) ^ (1 / 14 : ℝ) < (q : ℝ) := lt_of_not_ge hsmall
    have h := h₂ N hN₂ q hq hmiddle hqt χ hχ
    calc
      ‖∑' p : Nat.Primes,
              (if ((p : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N then
                χ (p : ℕ) * ((Real.exp (-(((p : ℕ) : ℝ) / (N : ℝ)))) : ℂ) else 0)‖ ^ 2 ≤
          C₂ * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := h
      _ ≤ (C₁ + C₂) * ((N : ℝ) / (q : ℝ) * Real.log N ^ 5) := by
        have hc : C₂ ≤ C₁ + C₂ := by linarith
        exact mul_le_mul_of_nonneg_right hc hW

end LeanLab.Linnik1951
