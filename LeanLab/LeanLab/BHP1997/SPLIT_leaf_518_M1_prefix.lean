/-
Split of the sealed prefix mean-square estimate into its negative-frequency and
positive-frequency integral bounds. Each leaf bounds one of the two integrals that the
sealed estimate adds; the assembly adds the two bounds with their constants controlled
uniformly in the prefix cut.

Both leaves are open; the assembly is fully proved.
-/
import LeanLab.BHP1997.Fable1129M1Split

namespace LeanLab.BHP1997.Fable1129M1Split
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split
open scoped BigOperators
open MeasureTheory

/-- LEAF: bound the negative-frequency integral of the prefix polynomial, namely the
integral over `t` from `-x^(11/20+ε)` to `-exp(log x^(1/3))`, by a constant times the
standard main factor and a negative logarithm power, uniformly over the prefix cut `i`. -/
theorem leaf_518_M1_prefix_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- LEAF: bound the positive-frequency integral of the prefix polynomial, namely the
integral over `t` from `exp(log x^(1/3))` to `x^(11/20+ε)`, by a constant times the
standard main factor and a negative logarithm power, uniformly over the prefix cut `i`. -/
theorem leaf_518_M1_prefix_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- The sealed prefix estimate assembled from the negative-frequency and
positive-frequency bounds. -/
theorem leaf_518_M1_prefix_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cneg, hneg⟩ := leaf_518_M1_prefix_neg h4 h9 hε hε8 A hA
  obtain ⟨Cpos, hpos⟩ := leaf_518_M1_prefix_pos h4 h9 hε hε8 A hA
  set M : ℝ := max (max Cneg Cpos) 1 with hM
  refine ⟨2 * M, fun x hx q hq hqs i hi => ?_⟩
  have hM1 : 1 ≤ M := le_max_right _ _
  have hx1 : 1 ≤ x := by linarith
  have hCneg : Cneg ≤ x := by
    have h1 : Cneg ≤ M := le_trans (le_max_left Cneg Cpos) (le_max_left _ 1)
    linarith
  have hCpos : Cpos ≤ x := by
    have h1 : Cpos ≤ M := le_trans (le_max_right Cneg Cpos) (le_max_left _ 1)
    linarith
  have hbneg := hneg x hCneg q hq hqs i hi
  have hbpos := hpos x hCpos q hq hqs i hi
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hden0 : 0 ≤ (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 := sq_nonneg _
  have hfrac0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 :=
    div_nonneg hY0 hden0
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hL0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0 _
  have hR0 : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A) := mul_nonneg hfrac0 hL0
  have hmul : ∀ C : ℝ,
      C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) =
        C * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) := fun C => by ring
  rw [hmul] at hbneg hbpos ⊢
  have h1 : Cneg * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A)) ≤
      M * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A)) := by
    refine mul_le_mul_of_nonneg_right ?_ hR0
    exact le_trans (le_max_left Cneg Cpos) (le_max_left _ 1)
  have h2 : Cpos * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A)) ≤
      M * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A)) := by
    refine mul_le_mul_of_nonneg_right ?_ hR0
    exact le_trans (le_max_right Cneg Cpos) (le_max_left _ 1)
  calc
    _ ≤ Cneg * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) +
        Cpos * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) := add_le_add hbneg hbpos
    _ ≤ M * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) +
        M * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) := add_le_add h1 h2
    _ = 2 * M * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A)) := by ring

end LeanLab.BHP1997.Fable1129M1Split
