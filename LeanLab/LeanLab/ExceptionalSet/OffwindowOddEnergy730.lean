import LeanLab.ExceptionalSet.BhowmikGrimmelt2026
import LeanLab.ExceptionalSet.OddMangoldtEnergy730
import LeanLab.ExceptionalSet.OddModelEnergy730

/-!
The short odd frequencies in the off window assembly.
The finite Mangoldt convolution and the model are from Pintz and Althöfer pages 5, 8 and 9.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open Finset AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)
open LeanLab.ExceptionalSet.PintzAlthofer2026Model (Vfun)
open OfwShort (odd_mangoldt_energy odd_model_energy)

/-- The exact short odd off window estimate follows from the two short odd energy bounds. -/
theorem offwindow_odd_energy (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (_hΘ2 : Θ < 3 / 4)
    (_hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (_hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖((RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨C₁, hC₁, X₁, h₁⟩ := odd_mangoldt_energy
  obtain ⟨C₂, hC₂, X₂, h₂⟩ := odd_model_energy ε hε
  refine ⟨2 * (C₁ + C₂), by positivity, max 1 (max X₁ X₂), fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  let P : ℤ → Prop := fun n => 0 ≤ n ∧ n ≤ (X : ℤ) ∧
    n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
  let a : ℤ → ℂ := fun n => ((RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let b : ℤ → ℂ := fun n => fourierCoeff (Vfun X X.sqrt X.sqrt) n
  let energy : (ℤ → ℂ) → ℤ → ℝ := fun f n => if P n then ‖f n‖ ^ 2 else 0
  have hs (f : ℤ → ℂ) : Summable (energy f) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) X)
    intro n hn
    exact ite_eq_right (fun h : P n => hn (mem_Icc.mpr ⟨h.1, h.2.1⟩))
  have hbound : ∀ n, energy (a - b) n ≤ 2 * energy a n + 2 * energy b n := by
    intro n
    dsimp only [energy, Pi.sub_apply]
    split_ifs
    · have htri := norm_sub_le (a n) (b n)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖a n‖ - ‖b n‖)]
    · norm_num
  have hsum := (hs (a - b)).tsum_le_tsum hbound (((hs a).mul_left 2).add ((hs b).mul_left 2))
  rw [((hs a).mul_left 2).tsum_add ((hs b).mul_left 2), tsum_mul_left, tsum_mul_left] at hsum
  have ha : (∑' n, energy a n) ≤ C₁ * (X : ℝ) ^ (2 : ℝ) := by
    simpa only [energy, a, P, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h₁ X (by omega)
  have hb : (∑' n, energy b n) ≤ C₂ * (X : ℝ) ^ (5 / 2 + ε) := h₂ X (by omega)
  have hpa := Real.rpow_le_rpow_of_exponent_le hX1 (show (2 : ℝ) ≤ 3 / 2 + 2 * Θ + ε by linarith)
  have hpb := Real.rpow_le_rpow_of_exponent_le hX1 (show 5 / 2 + ε ≤ 3 / 2 + 2 * Θ + ε by linarith)
  exact hsum.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hpa hC₁)) (by norm_num))
    (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hpb hC₂)) (by norm_num))).trans_eq (by ring))

end LeanLab.ExceptionalSet.BG2026.Decomp522a

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.offwindow_odd_energy
