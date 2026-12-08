import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_relative1129

/-!
Split of the truncated explicit formula target into four steps.

The first leaf selects the initial positive parameters. The second leaf supplies the uniform remainder
estimate after the height and truncation parameters have been fixed. The third leaf selects the
power parameter at every sufficiently large scale. The fourth leaf selects the indexed zero family.
The assembly below combines the four steps and contains no `sorry`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real
open scoped Classical

noncomputable section

/-- LEAF. Select a positive initial exponent and positive decay and remainder constants. -/
theorem LEAF_F7130_parameter_constants :
    ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
      ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B := by
  use 1
  constructor
  · norm_num
  · intro ε' hε' hε'le
    use 1, 0, 1, 1
    constructor <;> norm_num

/-- LEAF. After the initial constants and the height and truncation thresholds are fixed, give the
positive inner exponent, the nonnegative remainder constant, a scale threshold, and the uniform
remainder estimate for every admissible power and every indexed zero family. -/
theorem LEAF_F7130_remainder_estimate
    (ε' c B H₀ T₀ : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
      ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ,
        ∀ X : ℕ, X₀ ≤ X →
          ∀ P : ℝ,
            (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P →
            P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) →
            ∀ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
              z 0 = ⟨1, 1, 1⟩ →
              (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) →
              (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
                analyticOrderNatAt (Lfun481 w.2.1) w.2.2) →
              ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
                ‖elazMajor1762 X n P ε₁ -
                  ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i *
                    elazSign1762 j * gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
                  B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                    B' * (X : ℝ) ^ (1 - ε₁ / 2) := by
  sorry

/-- LEAF. Select at each sufficiently large scale a power parameter between the shifted and the
unshifted power of the scale. -/
theorem LEAF_F7130_power_choice (ε' : ℝ) (hε' : 0 < ε') :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ P : ℝ,
        (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧
        P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) := by
  use 1
  intro X hX
  have hX_ge_one : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have h_exp_lt : ((41 : ℝ) / 100 - ε' : ℝ) < (41 : ℝ) / 100 := by linarith
  use (X : ℝ) ^ ((41 : ℝ) / 100 - ε')
  constructor
  · -- Lower bound: equality by reflexivity
    <;> rfl
  · -- Upper bound: since 41/100 - ε' < 41/100 and X ≥ 1, we have X^(41/100 - ε') ≤ X^(41/100)
    have h₁ : (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ (X : ℝ) ^ ((41 : ℝ) / 100) := by
      apply Real.rpow_le_rpow_of_le_left
      · linarith
      · linarith
    linarith

/-- LEAF. Select an indexed zero family with the pole at index zero, all other entries in the zero
box, and multiplicities bounded by the analytic orders. -/
theorem LEAF_F7130_zero_family (X P H T : ℝ) :
    ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
      z 0 = ⟨1, 1, 1⟩ ∧
      (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
      (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
        analyticOrderNatAt (Lfun481 w.2.1) w.2.2) := by
  refine ⟨0, fun _ => ⟨1, 1, 1⟩, rfl, ?_, ?_⟩
  · intro i hi
    have hi₀ : i = 0 := by
      apply Fin.ext
      have hi' := i.isLt
      omega
    exact absurd hi₀ hi
  · intro w
    have hcard :
        (univ.filter (fun i : Fin (0 + 1) =>
          i ≠ 0 ∧ (fun _ => (⟨1, 1, 1⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)) i = w)).card = 0 := by
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_iff_forall_notMem.2 ?_
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hi₀ : i = 0 := by
        apply Fin.ext
        have hi' := i.isLt
        omega
      exact hi.1 hi₀
    rw [hcard]
    exact Nat.zero_le _

/-- Assembly of the truncated explicit formula from the four leaves. -/
theorem pintz_explicit_formula_truncated1129_F7130 :
    ∃ ε'₀ : ℝ, 0 < ε'₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε'₀ →
      ∃ c B H₀ T₀ : ℝ, 0 < c ∧ 0 ≤ B ∧
      ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
        ∃ ε₁ B' : ℝ, 0 < ε₁ ∧ 0 ≤ B' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
          ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
            z 0 = ⟨1, 1, 1⟩ ∧
            (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
            (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
              analyticOrderNatAt (Lfun481 w.2.1) w.2.2) ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ X → Even n →
              ‖elazMajor1762 X n P ε₁ -
                ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
                  gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
                B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
                  B' * (X : ℝ) ^ (1 - ε₁ / 2) := by
  obtain ⟨ε'₀, hε'₀, hparameters⟩ := LEAF_F7130_parameter_constants
  refine ⟨ε'₀, hε'₀, ?_⟩
  intro ε' hε' hε'le
  obtain ⟨c, B, H₀, T₀, hc, hB⟩ := hparameters ε' hε' hε'le
  refine ⟨c, B, H₀, T₀, hc, hB, ?_⟩
  intro H T hH hT
  obtain ⟨ε₁, B', hε₁, hB', X₀remainder, hremainder⟩ :=
    LEAF_F7130_remainder_estimate ε' c B H₀ T₀ hc hB H T hH hT
  obtain ⟨X₀power, hpower⟩ := LEAF_F7130_power_choice ε' hε'
  let X₀ : ℕ := max X₀remainder X₀power
  refine ⟨ε₁, B', X₀, hε₁, hB', ?_⟩
  intro X hX
  obtain ⟨P, hPlower, hPupper⟩ :=
    hpower X (le_trans (le_max_right _ _) hX)
  obtain ⟨K, z, hz0, hbox, hmultiplicity⟩ := LEAF_F7130_zero_family X P H T
  refine ⟨P, hPlower, hPupper, K, z, hz0, hbox, hmultiplicity, ?_⟩
  exact hremainder X (le_trans (le_max_left _ _) hX) P hPlower hPupper K z hz0 hbox
    hmultiplicity

end
end LeanLab.LPZ2007
