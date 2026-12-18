import LeanLab.LPZ2007.FarRemainder839
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
Pintz 2018 page 24, display 8.7.
The pointwise endpoint error gives a power-saving conductor average.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory

/-- The square-root-scale endpoint error over intervals of length at most
rQ contributes at most C squared times X to the power nine tenths.
The sum runs over arbitrary subsets of the characters at each level. -/
theorem pintz_endpoint_variance869 :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ P : ℝ, 0 < P → P ≤ X ^ ((41 : ℝ) / 100) →
      ∀ C : ℝ, 0 ≤ C → ∀ (A : (r : ℕ) → Finset (DirichletCharacter ℂ r))
        (a b : ℕ → ℝ) (E : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ),
      let Q := X / P
      (∀ r ∈ Icc 1 ⌊P⌋₊, a r ≤ b r ∧ b r - a r ≤ (r : ℝ) * Q) →
      (∀ r ∈ Icc 1 ⌊P⌋₊, ∀ χ ∈ A r,
        IntervalIntegrable (fun x => ‖E r χ x‖ ^ 2) volume (a r) (b r)) →
      (∀ r ∈ Icc 1 ⌊P⌋₊, ∀ χ ∈ A r, ∀ x ∈ Set.Icc (a r) (b r),
        ‖E r χ x‖ ≤ C * (Real.log X ^ 2 * √X / ((r : ℝ) * Q))) →
      (∑ r ∈ Icc 1 ⌊P⌋₊, ∑ χ ∈ A r, ∫ x : ℝ in a r..b r, ‖E r χ x‖ ^ 2) ≤
        C ^ 2 * X ^ ((9 : ℝ) / 10) := by
  classical
  obtain ⟨Y, hY⟩ := eq25_far_endpoint_remainder839
  refine ⟨max 2 Y, ?_⟩
  intro X hX P hP hXP C hC A a b E Q hI hE hpoint
  have hXpos : 0 < X := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left _ _).trans hX)
  have hQ : 0 < Q := div_pos hXpos hP
  let U (r : ℕ) := Real.log X ^ 2 * √X / ((r : ℝ) * Q)
  have hcard (r : ℕ) (hr : r ∈ Icc 1 ⌊P⌋₊) : (A r).card ≤ r := by
    letI : NeZero r := ⟨Nat.ne_of_gt (mem_Icc.mp hr).1⟩
    refine (card_le_univ (A r)).trans ?_
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le r
  have hrow (r : ℕ) (hr : r ∈ Icc 1 ⌊P⌋₊) (χ : DirichletCharacter ℂ r) (hχ : χ ∈ A r) :
      (∫ x : ℝ in a r..b r, ‖E r χ x‖ ^ 2) ≤ (r : ℝ) * Q * (C * U r) ^ 2 := by
    calc
      _ ≤ ∫ _x : ℝ in a r..b r, (C * U r) ^ 2 := by
        apply intervalIntegral.integral_mono_on (hI r hr).1 (hE r hr χ hχ) intervalIntegrable_const
        intro x hx
        exact pow_le_pow_left₀ (norm_nonneg _) (hpoint r hr χ hχ x hx) 2
      _ = (b r - a r) * (C * U r) ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hI r hr).2 (sq_nonneg _)
  calc
    _ ≤ ∑ r ∈ Icc 1 ⌊P⌋₊, (r : ℝ) * ((r : ℝ) * Q) * (C * U r) ^ 2 := by
      apply sum_le_sum
      intro r hr
      refine (sum_le_sum (hrow r hr)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hc : ((A r).card : ℝ) ≤ r := by exact_mod_cast hcard r hr
      have hq : 0 ≤ (r : ℝ) * Q * (C * U r) ^ 2 := by positivity
      calc
        _ ≤ (r : ℝ) * ((r : ℝ) * Q * (C * U r) ^ 2) := mul_le_mul_of_nonneg_right hc hq
        _ = _ := by ring
    _ = C ^ 2 * ∑ r ∈ Icc 1 ⌊P⌋₊, (r : ℝ) * ((r : ℝ) * Q) * (U r) ^ 2 := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      have hP' : P ≤ X ^ (0.41 : ℝ) := by
        rw [show (0.41 : ℝ) = 41 / 100 by norm_num]
        exact hXP
      simpa only [U, Q, show (0.9 : ℝ) = 9 / 10 by norm_num] using
        hY X ((le_max_right _ _).trans hX) P hP hP'

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_endpoint_variance869
