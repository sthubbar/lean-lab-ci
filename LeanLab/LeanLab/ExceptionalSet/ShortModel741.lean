/-
Pintz and Althöfer page 8, display 4.16. The energy on the odd frequencies.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.OddSeries741
import LeanLab.ExceptionalSet.RamanujanGrowth741

namespace LeanLab.ExceptionalSet.ShortModel741

open Finset Real AddCircle PintzAlthofer2026Model

/-- On the odd indices through X the main Ramanujan series vanishes and only the model error remains. -/
theorem short_model (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  classical
  obtain ⟨K, hK, hg⟩ := RamanujanGrowth741.model_growth_series (ε / 2) (by positivity)
  refine ⟨2 * K ^ 2, by positivity, 4, ?_⟩
  intro X hX
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hp : (0 : ℝ) < X := by linarith
  let S := Icc (0 : ℤ) X
  let P := Nat.sqrt X
  let W := K * (X : ℝ) ^ (3 / 4 + ε / 2)
  rw [tsum_eq_sum (s := S) (fun n hn => by
    split_ifs with h
    · exact (hn (mem_Icc.mpr ⟨h.1, h.2.1⟩)).elim
    · rfl)]
  have hterm (n : ℤ) (hn : n ∈ S) :
      (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
        then ‖fourierCoeff (Vfun X P P) n‖ ^ 2 else 0) ≤ W ^ 2 := by
    split_ifs with h
    · have he : (n.toNat : ℤ) = n := Int.toNat_of_nonneg h.1
      have ho : Odd n.toNat := by
        apply Nat.not_even_iff_odd.mp
        intro hev
        exact h.2.2 (mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), hev⟩, he⟩)
      have hn1 : 1 ≤ n.toNat := by obtain ⟨j,hj⟩ := ho; omega
      have hh := hg X n.toNat hX hn1 (by omega)
      rw [OddSeries741.odd_singular_series_zero _ ho, mul_zero, Complex.ofReal_zero, sub_zero, he] at hh
      exact pow_le_pow_left₀ (norm_nonneg _) hh 2
    · positivity
  calc _ ≤ ∑ _n ∈ S, W ^ 2 := sum_le_sum hterm
    _ = ((X : ℝ) + 1) * W ^ 2 := by simp [S, Int.card_Icc]
    _ ≤ (2 * (X : ℝ)) * W ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by
      dsimp [W]
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
      have he : (X : ℝ) * (X : ℝ) ^ ((3 / 4 + ε / 2) * (2 : ℕ)) = (X : ℝ) ^ (5 / 2 + ε) := by
        nth_rw 1 [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hp]
        congr 1
        push_cast
        ring
      calc _ = 2 * K ^ 2 * ((X : ℝ) * (X : ℝ) ^ ((3 / 4 + ε / 2) * (2 : ℕ))) := by ring
        _ = _ := by rw [he]

#print axioms short_model

end LeanLab.ExceptionalSet.ShortModel741
