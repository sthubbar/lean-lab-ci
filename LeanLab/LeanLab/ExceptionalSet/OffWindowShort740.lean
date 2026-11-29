import LeanLab.ExceptionalSet.OffWindowModel740
import LeanLab.ExceptionalSet.OddPrimeEnergy740

/-!
The short off window frequency estimate in the reconstruction for P0029 page 13 display 3.8.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.BG2026
open Finset Real AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Model

/-- The entire short off window error has the five halves energy bound for every positive
epsilon. The estimate here requires no zero free region. -/
theorem short_off_window_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
          Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5/2 + ε) := by
  classical
  obtain ⟨A,hA,Y,ha⟩ := odd_damped_prime_power_energy
  obtain ⟨B,hB,Z,hb⟩ := odd_model_energy ε hε
  refine ⟨2*A+2*B, by positivity, max (max Y Z) 1, fun X hX => ?_⟩
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_right _ _).trans hX
  let S := (Icc (0:ℤ) X).filter (fun n =>
    n ∉ ((range (X+1)).filter Even).image (fun k : ℕ => (k:ℤ)))
  let a (n : ℤ) := LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat * exp (-(n.toNat:ℝ)/X)
  let b (n : ℤ) := fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n
  have hsum (g : ℤ → ℝ) : (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X:ℤ) ∧
      n ∉ ((range (X+1)).filter Even).image (fun k : ℕ => (k:ℤ)) then g n else 0) =
      ∑ n ∈ S, g n := by
    simp_rw [show ∀ n : ℤ, (0 ≤ n ∧ n ≤ (X:ℤ) ∧ n ∉ ((range (X+1)).filter Even).image
        (fun k : ℕ => (k:ℤ))) ↔ n ∈ S by intro n; simp [S, and_assoc]]
    rw [tsum_eq_sum (s := S) (by intro n hn; simp [hn])]
    exact sum_congr rfl fun n hn => ite_eq_left hn
  have h₁ := ha X (((le_max_left _ _).trans (le_max_left _ _)).trans hX)
  have h₂ := hb X (((le_max_right _ _).trans (le_max_left _ _)).trans hX)
  rw [hsum] at h₁ h₂ ⊢
  change (∑ n ∈ S, a n ^ 2) ≤ _ at h₁
  change (∑ n ∈ S, ‖b n‖ ^ 2) ≤ _ at h₂
  change (∑ n ∈ S, ‖(a n : ℂ) - b n‖^2) ≤ _
  calc _ ≤ ∑ n ∈ S, (2*(a n)^2+2*‖b n‖^2) := by
          apply sum_le_sum
          intro n hn
          have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((a n):ℂ) (b n)) 2
          rw [Complex.norm_real, Real.norm_eq_abs] at hh
          nlinarith only [hh, sq_abs (a n), sq_nonneg (|a n| - ‖b n‖)]
    _ = 2*(∑ n ∈ S, a n^2) + 2*(∑ n ∈ S, ‖b n‖^2) := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by
          have hp := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (2:ℝ) ≤ 5/2+ε)
          nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hp hA]

end LeanLab.ExceptionalSet.BG2026
