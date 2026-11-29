import LeanLab.ExceptionalSet.DivisorEnvelopeFinite730
import LeanLab.ExceptionalSet.DivisorEnvelopeTail730
import LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-!
P0082 page 359 displays 14 and 15, the sum of the positive divisor envelopes.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Decomp527a (divisorError)

/-- P0082 page 359 displays 14 and 15. The total divisor envelope for coprime m and r
is bounded by the divisor count of m times an arbitrarily small power loss from inverse P. -/
theorem divisorError_tau_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        divisorError r P m ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  obtain ⟨A, hA, hfinite⟩ := divisorError_finite_bound ε hε
  obtain ⟨B, hB, htail⟩ := divisorError_tail_bound ε hε
  refine ⟨A + B, add_pos hA hB, fun r P m hP hr hrP hm hcop => ?_⟩
  have hP0 : 0 < P := by linarith
  have hleft := div_le_div_of_nonneg_right (hfinite r P m hP hr hrP hm hcop) hP0.le
  have hnorm : (A * (m.toNat.divisors.card : ℝ) * P ^ ε) / P =
      A * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
    rw [mul_div_assoc, ← Real.rpow_sub_one hP0.ne']
  rw [hnorm] at hleft
  unfold divisorError
  rw [div_mul_eq_mul_div]
  calc
    _ ≤ A * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) +
        B * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) :=
      add_le_add hleft (htail r P m hP hr hrP hm hcop)
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
