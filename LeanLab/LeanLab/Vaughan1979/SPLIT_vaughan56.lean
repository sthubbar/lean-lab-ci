/-
Split of vaughan56 into an analytic large odd input and elementary assembly steps.
AI-written Lean code. Binary Goldbach remains open.
-/
import LeanLab.Vaughan1979.Statements
import LeanLab.PNTPort.PsiChi.Unconditional

namespace LeanLab.Vaughan1979
open Real LeanLab.ExceptionalSet LeanLab.SchnirelmannConstant

/-- LEAF. The analytic large odd input: all sufficiently large odd natural numbers
are sums of at most three primes. This is the single deep input; it is not the target
and gives only the odd tail at three primes. -/
theorem vaughan56_large_odd_ternary_q7m4 :
    ∃ n1 : ℕ, ∀ n : ℕ, Odd n → n1 < n → AtMostPrimes 3 n := by
  obtain ⟨C, hC⟩ := _root_.LeanLab.PNTPort.PsiChi.vinogradov_three_primes
  refine ⟨⌈C⌉₊ + 1, fun n hodd hlt => ?_⟩
  have hCn : C ≤ (n : ℝ) := by
    have h1 : (↑⌈C⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hlt
    have h2 : C ≤ (↑⌈C⌉₊ : ℝ) := Nat.le_ceil C
    linarith
  obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := hC n hodd hCn
  refine ⟨[p, q, r], by simp, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact hp
    · rw [h]; exact hq
    · rw [h]; exact hr
  · simp only [List.sum_cons, List.sum_nil]
    omega

/-- LEAF. The elementary shift identity for even numbers above 3: subtracting 3
leaves an odd number, and adding 3 back recovers n. -/
theorem vaughan56_even_shift_q7m4 :
    ∀ n : ℕ, Even n → 3 < n → Odd (n - 3) ∧ (n - 3) + 3 = n := by
  intro n hEven hgt
  obtain ⟨k, hk⟩ := hEven
  have hOdd : Odd (n - 3) := by
    refine ⟨k - 2, ?_⟩
    omega
  have hEq : (n - 3) + 3 = n := by
    exact Nat.sub_add_cancel (Nat.le_of_lt hgt)
  exact ⟨hOdd, hEq⟩

/-- LEAF. The elementary list bound: from at most three primes summing to m, adding
the prime 3 yields at most six primes summing to m + 3. -/
theorem vaughan56_add_three_atMost_q7m4 :
    ∀ m : ℕ, AtMostPrimes 3 m → AtMostPrimes 6 (m + 3) := by
  intro m h
  obtain ⟨l, hl, hp, hs⟩ := h
  refine ⟨l ++ [3], ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro p hpl
    rcases List.mem_append.mp hpl with h' | h'
    · exact hp p h'
    · simp only [List.mem_singleton] at h'
      rw [h']
      exact Nat.prime_three
  · rw [List.sum_append, hs]
    simp

/-- Assembly of vaughan56 from the three leaves. -/
theorem vaughan56_split : ∃ n0 : ℕ, ∀ n : ℕ, n0 < n → AtMostPrimes 6 n := by
  obtain ⟨n1, h1⟩ := vaughan56_large_odd_ternary_q7m4
  refine ⟨n1 + 3, ?_⟩
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨hodd, hsum⟩ := vaughan56_even_shift_q7m4 n he (by omega)
    have hgt : n1 < n - 3 := by omega
    have h3 := h1 (n - 3) hodd hgt
    have h6 := vaughan56_add_three_atMost_q7m4 (n - 3) h3
    rwa [hsum] at h6
  · have hgt : n1 < n := by omega
    exact (h1 n ho hgt).mono (by norm_num)

end LeanLab.Vaughan1979
