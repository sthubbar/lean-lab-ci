import LeanLab.ExceptionalSet.Prep1121Trapezoid
import LeanLab.ExceptionalSet.Decomp538a

/-!
P0082 page 370 display 40. Rescale the existing period one trapezoid to period two.
This supplies the Fourier series input of SPLIT_leaf_parity_trapezoid_fourier.
The Fourier coefficient calculation and inversion are reused from main.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open LeanLab.ExceptionalSet.U1539 (eC hcheck)
open LeanLab.ExceptionalSet.DQLemma9 (trapL9 even_floor_iff_l9)
open LeanLab.ExceptionalSet.Prep1121Trapezoid

/-- P0082 page 370. The rescaled trapezoid equals the even floor indicator
at distance at least A from the integers. -/
theorem trapezoid_parity_profile (A : ℝ) (hA : 0 < A) (hA4 : A ≤ 1 / 4)
    (x : ℝ) (hx0 : A ≤ Int.fract x) (hx1 : Int.fract x ≤ 1 - A) :
    (trapL9 (2 * A) (x / 2) : ℂ) = if Even ⌊x⌋ then 1 else 0 := by
  have hA2 : 0 < 2 * A := by positivity
  have hA21 : 2 * A < 1 := by linarith
  set t := Int.fract (x / 2) with ht
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have hsame : trapL9 (2 * A) (x / 2) = trapL9 (2 * A) t := by
    simp only [trapL9, ht, Int.fract_fract]
  have heven : Even ⌊x⌋ ↔ t < 1 / 2 := by
    simpa only [ht, div_eq_mul_inv, one_div, one_mul, mul_comm] using even_floor_iff_l9 x
  by_cases he : Even ⌊x⌋
  · have htlt := heven.mp he
    have hxfl : ⌊x⌋ = 2 * ⌊x / 2⌋ := by
      rw [Int.floor_eq_iff]
      push_cast
      have hx : x = 2 * (⌊x / 2⌋ : ℝ) + 2 * t := by rw [ht, Int.fract]; ring
      constructor <;> linarith
    have hfrac : Int.fract x = 2 * t := by
      unfold Int.fract
      rw [hxfl]
      push_cast
      rw [ht, Int.fract]
      ring
    rw [if_pos he, hsame, trap_piece_flat (2 * A) hA2 hA21 t
      (by rw [hfrac] at hx0; linarith) (by rw [hfrac] at hx1; linarith)]
    norm_num
  · have htge : 1 / 2 ≤ t := le_of_not_gt (fun h => he (heven.mpr h))
    rw [if_neg he, hsame, trap_zero_upper (2 * A) hA2 t htge ht1.le]
    norm_num

/-- P0082 page 370 display 40. The trapezoid coefficients also have a
uniform inverse frequency bound, by factoring their existing formula. -/
theorem trapezoid_coeff_inv (Δ : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ < 1)
    (h : ℤ) (hh : h ≠ 0) :
    ‖hcheck (fun t => (trapL9 Δ t : ℂ)) h‖ ≤ 1 / (Real.pi * |(h : ℝ)|) := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have habs : 0 < |(h : ℝ)| := abs_pos.mpr hh0
  let u : ℝ := -((h : ℝ) * (Δ / 4))
  let v : ℝ := -((h : ℝ) * (1 / 2 - Δ / 4))
  have huv : u + v = -((h : ℝ) / 2) := by dsimp [u, v]; ring
  have hfactor : (1 : ℂ) - eC u - eC v + eC (-((h : ℝ) / 2)) =
      (1 - eC u) * (1 - eC v) := by
    rw [← huv, DQLemma9.eC_add_l9]
    ring
  have hzero : eC 0 = 1 := by simp [eC]
  have hsmall := Decomp538a.eC_norm_sub_le u 0
  rw [hzero, sub_zero, norm_sub_rev] at hsmall
  have hsmall' : ‖(1 : ℂ) - eC u‖ ≤ Real.pi * |(h : ℝ)| * Δ / 2 := by
    have hu : |u| = |(h : ℝ)| * (Δ / 4) := by
      simp only [u, abs_neg, abs_mul, abs_div, abs_of_pos hΔ, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [hu] at hsmall
    nlinarith
  have hbig : ‖(1 : ℂ) - eC v‖ ≤ 2 := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖eC v‖ := norm_sub_le _ _
      _ = 2 := by rw [U1539.norm_eC]; norm_num
  rw [leaf_trap_coeff_formula Δ hΔ hΔ1 h hh]
  change ‖-(((1 / (Real.pi ^ 2 * (h : ℝ) ^ 2 * Δ) : ℝ)) : ℂ) *
      (1 - eC u - eC v + eC (-((h : ℝ) / 2)))‖ ≤ _
  rw [hfactor, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), norm_mul]
  calc _ ≤ 1 / (Real.pi ^ 2 * (h : ℝ) ^ 2 * Δ) *
        ((Real.pi * |(h : ℝ)| * Δ / 2) * 2) := by gcongr
    _ = 1 / (Real.pi * |(h : ℝ)|) := by
      field_simp
      nlinarith [sq_abs (h : ℝ)]

/-- P0082 page 370 display 40. A period two trapezoid with the required
coefficient bounds and exact values away from the integer ramps. -/
theorem parity_trapezoid_series :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → A ≤ 1 / 4 →
      ∃ c : ℤ → ℂ,
        (∀ h : ℤ, ‖c h‖ ≤ C * (if h = 0 then 1 else
          min 1 (1 / (A * (h : ℝ) ^ 2)))) ∧
        ∀ x : ℝ, ∃ T : ℝ, 0 ≤ T ∧ T ≤ 1 ∧
          (A ≤ Int.fract x → Int.fract x ≤ 1 - A →
            (T : ℂ) = if Even ⌊x⌋ then 1 else 0) ∧
          HasSum (fun h : ℤ => c h * eC ((h : ℝ) / 2 * x)) (T : ℂ) := by
  refine ⟨1, one_pos, fun A hA hA4 => ?_⟩
  have hA2 : 0 < 2 * A := by positivity
  have hA21 : 2 * A < 1 := by linarith
  refine ⟨fun h => hcheck (fun t => (trapL9 (2 * A) t : ℂ)) h, ?_, fun x => ?_⟩
  · intro h
    obtain ⟨hhalf, hsq⟩ := trapezoid_coeff_split (2 * A) hA2 hA21 h
    rw [one_mul]
    split_ifs with hh
    · linarith
    · apply le_min (by linarith)
      have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh
      have hd : 0 < A * (h : ℝ) ^ 2 := by positivity
      have hle : (41 / 100 : ℝ) / (2 * A * (h : ℝ) ^ 2) ≤
          1 / (A * (h : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hd]
        nlinarith
      exact (hsq hh).trans hle
  · obtain ⟨h0, h1⟩ := trap_bounds (2 * A) (x / 2)
    refine ⟨trapL9 (2 * A) (x / 2), h0, h1,
      fun hx0 hx1 => trapezoid_parity_profile A hA hA4 x hx0 hx1, ?_⟩
    convert trapezoid_series_split (2 * A) hA2 hA21 (x / 2) using 1
    congr 1
    funext h
    congr 2
    ring

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.trapezoid_parity_profile
#print axioms LeanLab.ExceptionalSet.Task722.parity_trapezoid_series

#print axioms LeanLab.ExceptionalSet.Task722.trapezoid_coeff_inv
