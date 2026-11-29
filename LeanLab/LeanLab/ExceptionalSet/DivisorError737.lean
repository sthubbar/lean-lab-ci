import LeanLab.ExceptionalSet.DivisorFinite737
import LeanLab.ExceptionalSet.DivisorTail737
import LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-! The common error term in P0082 page 359 displays 14 and 15.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open UpJ200.Decomp527a

/-- The total divisor error is bounded by the divisor count times P to the power ε minus one. -/
theorem divisor_error :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        divisorError r P m ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  obtain ⟨A, hA, H⟩ := divisor_finite ε hε
  obtain ⟨B, hB, J⟩ := divisor_tail ε hε
  refine ⟨A + B, by positivity, fun r P m hP hr hrP hm hg => ?_⟩
  have hP0 : 0 < P := by linarith
  have hf := div_le_div_of_nonneg_right (H r P m hP hr hrP hm hg) hP0.le
  have ht := J r P m hP hr hrP hm hg
  rw [Real.rpow_sub_one hP0.ne'] at ht ⊢
  unfold divisorError
  convert add_le_add hf ht using 1 <;> ring

end LeanLab.ExceptionalSet.Task737
