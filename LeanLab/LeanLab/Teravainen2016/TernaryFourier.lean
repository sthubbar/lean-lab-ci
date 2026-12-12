/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TernaryCounting
import LeanLab.Teravainen2016.Prop21

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Fourier inversion at the zero residue for the threefold convolution. -/
theorem conv3_at_modulus_fourier (N : ℕ) [NeZero N] (f g h : ℕ → ℝ) :
    (conv3 N f g h N : ℂ) =
      ∑ ξ ∈ range N, fhat N f ξ * fhat N g ξ * fhat N h ξ := by
  have hN := NeZero.pos N
  have hconv : conv3 N f g h N = conv N f (conv N g h) 0 := by
    unfold conv3 conv
    simp only [zero_add]
    have idx (n k : ℕ) (hn : n < N) (hk : k < N) :
        (((N - n) % N + N - k) % N) = (N + 2 * N - n - k) % N := by
      change (N - n) % N + N - k ≡ N + 2 * N - n - k [MOD N]
      apply Nat.ModEq.add_right_cancel' k
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      calc
        (N - n) % N + N ≡ N - n + N [MOD N] := (Nat.mod_modEq _ _).add_right _
        _ ≡ N - n + N + N [MOD N] := by simp [Nat.ModEq]
        _ = N + 2 * N - n := by omega
    simp_rw [← mul_assoc, mul_comm (f _) (N : ℝ)⁻¹, mul_assoc (N : ℝ)⁻¹, ← mul_sum]
    rw [← mul_assoc, ← mul_inv_rev, ← sq]
    congr 1
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [idx n k (mem_range.mp hn) (mem_range.mp hk)]
    ring
  let F := conv N f (conv N g h)
  let Fz := fun x : ZMod N => (F x.val : ℂ)
  have inv : (F 0 : ℂ) = ∑ ξ ∈ range N, fhat N F ξ := by
    rw [← sum_zmod_val]
    simp_rw [fhat_eq_normalizedDFT, ZMod.natCast_zmod_val]
    change _ = ∑ ξ, (N : ℂ)⁻¹ * ZMod.dft Fz ξ
    rw [← mul_sum, ← ZMod.dft_apply_zero, ZMod.dft_dft]
    simp [Fz, NeZero.ne (N : ℂ)]
  rw [hconv, inv]
  simp [F, fhat_conv, mul_assoc]

/-- The three Fourier moments dominate the product left after taking half a power
from the first coefficient in the proof of Theorem 2.3. -/
theorem ternary_moment_product (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt a * b * c ≤ a ^ ((5 : ℝ) / 2) + b ^ ((5 : ℝ) / 2) + c ^ ((5 : ℝ) / 2) := by
  let m := max a (max b c)
  have ha' : a ≤ m := le_max_left _ _
  have hb' : b ≤ m := (le_max_left b c).trans (le_max_right _ _)
  have hc' : c ≤ m := (le_max_right b c).trans (le_max_right _ _)
  have hm := ha.trans ha'
  calc
    _ ≤ Real.sqrt m * m * m := by gcongr
    _ = m ^ ((5 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show (5 : ℝ) / 2 = 1 / 2 + 1 + 1 by norm_num,
        Real.rpow_add_of_nonneg hm (by norm_num) (by norm_num), Real.rpow_add_of_nonneg hm (by norm_num) (by norm_num), Real.rpow_one]
    _ ≤ _ := by
      have h₁ := Real.rpow_nonneg ha ((5 : ℝ) / 2)
      have h₂ := Real.rpow_nonneg hb ((5 : ℝ) / 2)
      have h₃ := Real.rpow_nonneg hc ((5 : ℝ) / 2)
      dsimp [m]
      rcases le_total b c with h | h
      · rw [max_eq_right h]
        rcases le_total a c with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith
      · rw [max_eq_left h]
        rcases le_total a b with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith

end LeanLab.Teravainen2016
