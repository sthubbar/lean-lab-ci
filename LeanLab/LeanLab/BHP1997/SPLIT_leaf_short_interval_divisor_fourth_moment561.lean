/-
Split of theorem leaf_short_interval_divisor_fourth_moment561 in
LeanLab.BHP1997.Decomp561b: the unweighted fourth divisor moment on the even
part of the short frequency interval, display 2.8 of the folder.
One moment supply estimate plus three elementary estimates of the interval.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Dudek2014.SmallRange
import LeanLab.BHP1997.Decomp561b

namespace LeanLab.BHP1997.Decomp561b
open Finset Decomp561a

/-- LEAF: the analytic supply step. The fourth divisor moment over the even
frequencies of the short interval is at most a constant times the interval
length times the sixteenth power of the logarithm, plus one unit for each
frequency of the interval. The additive counting term is the loss the
divisor-quadruple count leaves at the short end of the range; the target
statement has to absorb it into the multiplicative factor, so this leaf is
strictly weaker than the target: any bound with a bounded additive error
qualifies, no divisibility saving between the sum and the length is assumed. -/
theorem leaf_fourth_moment_supply561 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4) ≤
        C * (intervalLength561 ε x * Real.log x ^ (16 : ℝ) +
          ((frequencies561 ε x).card : ℝ)) := by
  sorry

/-- LEAF: interval count. Every second integer in the closed range from the
ceiling of x to the floor of x plus the interval length is even, and the range
holds at most intervalLength561 ε x plus one integers, so the number of even
frequencies is at most twice the interval length. This is the step that lets
the additive counting term of the supply leaf be replaced by the length. -/
private theorem intervalLength561_ge_one_w6n2d (ε x : ℝ) (hε : 0 < ε) (hx : 3 ≤ x) :
    1 ≤ intervalLength561 ε x := by
  unfold intervalLength561
  apply Real.one_le_rpow
  · linarith
  · have h1 : (0 : ℝ) ≤ 2 * (1 / 16 - 1 / 10 ^ 5) := by norm_num
    exact mul_nonneg (by linarith) h1

theorem leaf_interval_card_le561 (ε x : ℝ) (hε : 0 < ε) (hx : 3 ≤ x) :
    ((frequencies561 ε x).card : ℝ) ≤ 2 * intervalLength561 ε x := by
  let H := intervalLength561 ε x
  have hH1 : 1 ≤ H := intervalLength561_ge_one_w6n2d ε x hε hx
  have hx0 : 0 ≤ x := by linarith
  have hsub : ((frequencies561 ε x).card : ℝ) ≤
      (Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hone : ((Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).card : ℝ) ≤ H + 1 := by
    rw [Nat.card_Icc]
    have h1 : ((⌊x + H⌋₊ : ℕ) : ℝ) ≤ x + H := Nat.floor_le (by linarith)
    have h2 : x ≤ ((⌈x⌉₊ : ℕ) : ℝ) := Nat.le_ceil x
    by_cases hc : ⌈x⌉₊ ≤ ⌊x + H⌋₊ + 1
    · rw [Nat.cast_sub hc]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc), Nat.cast_zero]; linarith
  exact hsub.trans (hone.trans (by linarith))

/-- LEAF: nondegeneracy of the interval. For x at least 3 the interval length is
the power x to a positive exponent, hence at least one, so the frequency range
never collapses to the empty set and the length can pay for the counting error. -/
theorem leaf_length_lower561 (ε x : ℝ) (hε : 0 < ε) (hx : 3 ≤ x) :
    1 ≤ intervalLength561 ε x := by
  exact intervalLength561_ge_one_w6n2d ε x hε hx

/-- LEAF: the logarithm itself is at least one on the range, so every positive
power of it is at least one as well. This is the step that converts the length
into length times the sixteenth logarithm power. -/
theorem leaf_log_lower561 (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  exact _root_.LeanLab.Dudek2014.log_ge_one hx

/-- The assembly: the target statement follows from the four leaves above, with
the constant of the supply leaf enlarged by 3 to absorb the counting term into
the length times the sixteenth logarithm power. -/
theorem leaf_short_interval_divisor_fourth_moment561_split :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4) ≤
        C * intervalLength561 ε x * Real.log x ^ (16 : ℝ) := by
  intro ε hε hε'
  obtain ⟨C₀, hC₀⟩ := leaf_fourth_moment_supply561 ε hε hε'
  refine ⟨3 * max C₀ 0 + 3, fun x hx => ?_⟩
  have hC₀0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hx3 : 3 ≤ x := by
    have h3 : 3 ≤ 3 * max C₀ 0 + 3 := by linarith
    exact h3.trans hx
  have hH1 : 1 ≤ intervalLength561 ε x := leaf_length_lower561 ε x hε hx3
  have hH0 : 0 ≤ intervalLength561 ε x := le_trans zero_le_one hH1
  have hL1 : 1 ≤ Real.log x ^ (16 : ℝ) :=
    Real.one_le_rpow (leaf_log_lower561 x hx3) (by norm_num)
  have hL0 : 0 ≤ Real.log x ^ (16 : ℝ) := le_trans zero_le_one hL1
  have hk0 : (0 : ℝ) ≤ ((frequencies561 ε x).card : ℝ) := Nat.cast_nonneg _
  have hcard : ((frequencies561 ε x).card : ℝ) ≤ 2 * intervalLength561 ε x :=
    leaf_interval_card_le561 ε x hε hx3
  have hHL : intervalLength561 ε x ≤ intervalLength561 ε x * Real.log x ^ (16 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hL1 hH0
    simpa using h
  have hsup := hC₀ x hx3
  calc
    (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4)
        ≤ C₀ * (intervalLength561 ε x * Real.log x ^ (16 : ℝ) +
            ((frequencies561 ε x).card : ℝ)) := hsup
    _ ≤ max C₀ 0 * (intervalLength561 ε x * Real.log x ^ (16 : ℝ) +
            ((frequencies561 ε x).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
        linarith [hHL, hL0, hH0, hk0]
    _ ≤ max C₀ 0 * (3 * (intervalLength561 ε x * Real.log x ^ (16 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hC₀0
        linarith [hHL, hcard]
    _ = 3 * max C₀ 0 * (intervalLength561 ε x * Real.log x ^ (16 : ℝ)) := by ring
    _ ≤ (3 * max C₀ 0 + 3) * (intervalLength561 ε x * Real.log x ^ (16 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hH0 hL0)
    _ = (3 * max C₀ 0 + 3) * intervalLength561 ε x * Real.log x ^ (16 : ℝ) := by ring

end LeanLab.BHP1997.Decomp561b
