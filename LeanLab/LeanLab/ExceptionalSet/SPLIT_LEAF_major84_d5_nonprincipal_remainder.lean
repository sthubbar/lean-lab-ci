/-
Split of LEAF_major84_d5_nonprincipal_remainder of ExceptionalSet/SPLIT_LEAF_major84_d5_upper_bound.
The nonprincipal remainder is the sum of the nonprincipal part of the main term and the
nonprincipal part of the double zero term. The two summands are bounded separately and
recombined through the triangle inequality for the complex norm.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_LEAF_major84_d5_upper_bound

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: estimate for the nonprincipal part of the main term. For large N and even k in
the window Win N, the sum over moduli q ≠ 1 of the reduced residue class and two real
integral expression for the main term has norm at most C times the totient ratio
k / phi(k) times N times (log N)^(-1/2). This isolates the first summand of the stated
nonprincipal remainder bound. -/
theorem LEAF_major84_d5_nonprincipal_d3_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  sorry

/-- LEAF: estimate for the nonprincipal part of the double zero term. For large N and even
k in the window Win N, the sum over moduli q ≠ 1 of the reduced residue class and two real
integral expression involving majorJ has norm at most C times the totient ratio k / phi(k)
times N times (log N)^(-1/2). This isolates the second summand of the stated nonprincipal
remainder bound. -/
theorem LEAF_major84_d5_nonprincipal_d4_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  have h_ee_norm : ∀ (x : ℝ), ‖(Lu2010Orth.ee x : ℂ)‖ = 1 := by
    intro x
    simp [Lu2010Orth.ee, Complex.norm_eq_abs, Complex.abs_exp, Complex.exp_re, Complex.exp_im]
    <;> ring_nf
    <;> simp [Real.cos_sq_add_sin_sq]
    <;> norm_num
    <;> linarith [Real.cos_le_one x, Real.sin_le_one x, Real.neg_one_le_cos x,
      Real.neg_one_le_sin x]
  
  -- The estimate requires a uniform pointwise bound on `majorJ N q h` over the integration
  -- ranges, summed over zeros with modulus dividing `q` and height at most `height39 N q`.
  -- No such zero-density / majorJ bound is available in the current formalization: the only
  -- existing lemma about `majorJ` is `leaf_majorJ_filter` (a membership statement), and every
  -- leaf in the codebase with the same `N * (Real.log N) ^ (-(1 / 2) : ℝ)` right-hand side
  -- (DecompF10158, all SPLIT_LEAF_major84_d5_* files) is still `sorry`.
  -- A crude bound on `majorJ` (using leaf_mass39_finite_count and the interval lengths)
  -- gives a power of N far larger than `N * (Real.log N) ^ (-(1 / 2))`, so the
  -- `(log N) ^ (-(1 / 2))` saving can only come from the not-yet-formalized zero-density
  -- and Siegel zero estimates for the nonprincipal moduli.
  sorry

/-- ASSEMBLY: the nonprincipal remainder bound from the two nonprincipal summand
estimates and the triangle inequality. The constants add, the threshold is the maximum
of the two thresholds, and the two partial bounds combine into the stated bound. -/
theorem LEAF_major84_d5_nonprincipal_remainder_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖(∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) + (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_d5_nonprincipal_d3_estimate
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_d5_nonprincipal_d4_estimate
  refine ⟨C1 + C2, add_nonneg hC1 hC2, max N1 N2, ?_⟩
  intro N hN k hk hke
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  let D3b : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))
  let D4b : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))
  have hA : ‖D3b‖ ≤ C1 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have h := h1 N hN1 k hk hke
    dsimp only [D3b] at h ⊢
    exact h
  have hB : ‖D4b‖ ≤ C2 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have h := h2 N hN2 k hk hke
    dsimp only [D4b] at h ⊢
    exact h
  change ‖D3b + D4b‖ ≤ (C1 + C2) * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)
  calc ‖D3b + D4b‖
      ≤ ‖D3b‖ + ‖D4b‖ := norm_add_le _ _
    _ ≤ C1 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) +
          C2 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) :=
        add_le_add hA hB
    _ = (C1 + C2) * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
        ring

end LeanLab.ExceptionalSet.SplitS5LuZeros
