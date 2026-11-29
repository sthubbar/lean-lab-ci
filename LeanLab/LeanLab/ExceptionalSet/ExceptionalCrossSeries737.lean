import LeanLab.ExceptionalSet.ExceptionalCrossFactor737
import LeanLab.Perelli1996.Absolute320

/-! Montgomery and Vaughan page 365 display 6.20.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open DirichletCharacter UpJ200.Lemma3MV617Integral LeanLab.Perelli1996

/-- The mixed exceptional series converges absolutely and satisfies display 6.20. -/
theorem exceptional_cross_series : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (_ : NeZero r)
    (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => ‖crossWeight χ q n‖) ∧
        ‖∑' q : ℕ, crossWeight χ q n‖ ≤
          C * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((n : ℝ) / (n.totient : ℝ)) := by
  obtain ⟨C, hC, H⟩ := exceptional_cross_factor
  obtain ⟨B, hB, J⟩ := Absolute320.sum_norm_le_ratio
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  intro r hr χ hp hχ _ n hn
  letI : NeZero r := hr
  let A := C * ‖χ (n : ZMod r)‖ ^ 2 * r / (r.totient : ℝ) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdom := (Series320.summable_norm_coefficient n hn).mul_left A
  have hle (k : ℕ) : ‖crossWeight χ (r * k) n‖ ≤ A * ‖Series320.coefficient n k‖ :=
    H r hr χ hp hχ n k hn
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle hdom
  have hj : Function.Injective (fun k : ℕ => r * k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos r) h
  have hz (q : ℕ) (hq : q ∉ Set.range (fun k : ℕ => r * k)) : ‖crossWeight χ q n‖ = 0 := by
    have hd : ¬ r ∣ q := fun ⟨k, h⟩ => hq ⟨k, h.symm⟩
    simp [crossWeight, tauInd, hd]
  have hsum := (hj.hasSum_iff hz).mp hs.hasSum
  refine ⟨hsum.summable, ?_⟩
  calc ‖∑' q : ℕ, crossWeight χ q n‖ ≤ ∑' q : ℕ, ‖crossWeight χ q n‖ :=
         norm_tsum_le_tsum_norm hsum.summable
       _ = _ := hsum.tsum_eq
       _ ≤ ∑' k : ℕ, A * ‖Series320.coefficient n k‖ := hs.tsum_le_tsum hle hdom
       _ = A * ∑' k : ℕ, ‖Series320.coefficient n k‖ := tsum_mul_left
       _ ≤ A * (B * ((n : ℝ) / n.totient)) := mul_le_mul_of_nonneg_left (J n hn) hA
       _ = _ := by simp only [A, Int.cast_natCast]; ring

end LeanLab.ExceptionalSet.Task737
