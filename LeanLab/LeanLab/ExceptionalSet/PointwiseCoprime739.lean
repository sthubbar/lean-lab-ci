import LeanLab.ExceptionalSet.PointwiseConductor739
import LeanLab.ExceptionalSet.SPLIT_feed1122p3_leaf_divisorError_tau_bound

/-!
Exact proofs of the three coprime divisor estimates accompanying P0082.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Supply465

open Finset
open LeanLab.ExceptionalSet.UpJ200.Decomp559b
  (leaf_divisorError_finite leaf_divisorError_tail leaf_divisorError_tau_bound)

/-- The finite estimate of P0082 page 359 display 14 with an arbitrary power loss. -/
theorem coprime_finite_envelope : type_of% @leaf_divisorError_finite := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := divisor_envelopes_power_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro r P m hP hr _ hm hg
  have he : m.natAbs = m.toNat := by omega
  have hbound := (h r P m hr (by linarith) (by omega)).1
  simpa only [hg, Nat.cast_one, mul_one, he] using hbound

/-- The tail estimate of P0082 page 359 display 15 with the same power loss. -/
theorem coprime_tail_envelope : type_of% @leaf_divisorError_tail := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := divisor_envelopes_power_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro r P m hP hr _ hm hg
  have he : m.natAbs = m.toNat := by omega
  have hbound := (h r P m hr (by linarith) (by omega)).2
  simpa only [hg, Nat.cast_one, mul_one, he] using hbound

/-- The combined coprime estimate for displays 14 and 15 on P0082 page 359. -/
theorem coprime_divisorError_bound : type_of% @leaf_divisorError_tau_bound := by
  intro ε hε
  obtain ⟨C1, hC1, H1⟩ := coprime_finite_envelope ε hε
  obtain ⟨C2, hC2, H2⟩ := coprime_tail_envelope ε hε
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro r P m hP hr hrP hm hg
  have hP0 : 0 < P := by linarith
  have h1 := H1 r P m hP hr hrP hm hg
  have h2 := H2 r P m hP hr hrP hm hg
  have hpow : P ^ ε / P = P ^ (ε - 1) := by
    rw [Real.rpow_sub_one hP0.ne']
  unfold LeanLab.ExceptionalSet.UpJ200.Decomp527a.divisorError
  have e1 : (r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
      = ((r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))) / P := by ring
  have h1' : (r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
      ≤ C1 * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
    rw [e1, div_le_iff₀ hP0, ← hpow]
    have : C1 * (m.toNat.divisors.card : ℝ) * (P ^ ε / P) * P
        = C1 * (m.toNat.divisors.card : ℝ) * P ^ ε := by field_simp
    rw [this]; exact h1
  have := add_le_add h1' h2
  linarith

end LeanLab.ExceptionalSet.Supply465
