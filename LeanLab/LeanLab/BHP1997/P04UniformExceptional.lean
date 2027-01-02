/-
P0069 pages 3 and 43. Uniform choice of the exceptional family in display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SieveConditionsC165
import Mathlib.Data.Nat.Find

namespace LeanLab.BHP1997.DecompC165d
open DecompC165b

/-- Auxiliary to P0069 pages 3 and 43. The exceptional family can be chosen before
the moment saving exponent. CONDITIONAL on the estimates with a separate family
for each saving exponent. -/
theorem p04_uniform_exceptional_family {ε : ℝ}
    (M : ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q) → ℝ)
    (R : ℝ → ℕ → ℝ) (hR : ∀ x q, 1 ≤ x → 1 ≤ q → q ≤ sieveQ ε x → 0 ≤ R x q)
    (h : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B →
      ∃ E : ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∃ C : ℝ,
        ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
          ((E x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
          M x q (E x q) ≤ C * R x q * Real.log x ^ (-B)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∃ C : ℝ,
        ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
          ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
          M x q (E A x q) ≤ C * R x q * Real.log x ^ (-B) := by
  classical
  have hh (A : ℝ) (j : ℕ) := h (max A 0 + 1) (by linarith [le_max_right A (0 : ℝ)])
    ((j : ℝ) + 1) (by positivity)
  choose E₀ C₀ h₀ using hh
  let ready (A x : ℝ) (j : ℕ) := C₀ A j ≤ x ∧ Real.exp (max 1 (C₀ A j)) ≤ x
  let k (A x : ℝ) := Nat.findGreatest (ready A x) ⌊x⌋₊
  refine ⟨fun A x => E₀ A (k A x) x, fun A hA B hB => ?_⟩
  let j := ⌈B⌉₊
  let C := max (max (C₀ A j) (Real.exp (max 1 (C₀ A j)))) (max 1 (j : ℝ))
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  have hC1 : (1 : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hx1 : 1 ≤ x := hC1.trans hx
  have hjfloor : j ≤ ⌊x⌋₊ := Nat.le_floor
    ((le_max_right (1 : ℝ) (j : ℝ)).trans ((le_max_right _ _).trans hx))
  have hj : ready A x j := ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hx),
    (le_max_right _ _).trans ((le_max_left _ _).trans hx)⟩
  have hk : ready A x (k A x) := Nat.findGreatest_spec (P := ready A x) hjfloor hj
  have hkj : j ≤ k A x := Nat.le_findGreatest (P := ready A x) hjfloor hj
  have hBk : B ≤ (k A x : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hkj)
  let L := Real.log x
  let Q := (q : ℝ) ^ (1 / 2 : ℝ)
  have hQ : 0 ≤ Q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLmax : max 1 (C₀ A (k A x)) ≤ L := by
    simpa only [Real.log_exp, L] using Real.log_le_log (Real.exp_pos _) hk.2
  have hL : 1 ≤ L := (le_max_left _ _).trans hLmax
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hCL : C₀ A (k A x) ≤ L := (le_max_right _ _).trans hLmax
  obtain ⟨hcard, hmoment⟩ := h₀ A (k A x) x hk.1 q hq hqQ
  rw [max_eq_left hA.le] at hcard
  change ((E₀ A (k A x) x q).card : ℝ) ≤ C * Q * L ^ (-2 * A) ∧
    M x q (E₀ A (k A x) x q) ≤ C * R x q * L ^ (-B)
  constructor
  · calc
      _ ≤ C₀ A (k A x) * Q * L ^ (-2 * (A + 1)) := hcard
      _ ≤ L * Q * L ^ (-2 * (A + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hQ) (Real.rpow_nonneg hL0.le _)
      _ = Q * (L ^ (1 : ℝ) * L ^ (-2 * (A + 1))) := by rw [Real.rpow_one]; ring
      _ = Q * L ^ (-2 * A - 1) := by rw [← Real.rpow_add hL0]; congr 2; ring
      _ ≤ Q * L ^ (-2 * A) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hQ
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right ((one_mul Q).symm.le.trans
          (mul_le_mul_of_nonneg_right hC1 hQ)) (Real.rpow_nonneg hL0.le _)
  · have hr := hR x q hx1 hq hqQ
    calc
      _ ≤ C₀ A (k A x) * R x q * L ^ (-((k A x : ℝ) + 1)) := hmoment
      _ ≤ L * R x q * L ^ (-((k A x : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hr) (Real.rpow_nonneg hL0.le _)
      _ = R x q * (L ^ (1 : ℝ) * L ^ (-((k A x : ℝ) + 1))) := by rw [Real.rpow_one]; ring
      _ = R x q * L ^ (-(k A x : ℝ)) := by rw [← Real.rpow_add hL0]; congr 2; ring
      _ ≤ R x q * L ^ (-B) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hBk)) hr
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right ((one_mul (R x q)).symm.le.trans
          (mul_le_mul_of_nonneg_right hC1 hr)) (Real.rpow_nonneg hL0.le _)

end LeanLab.BHP1997.DecompC165d
