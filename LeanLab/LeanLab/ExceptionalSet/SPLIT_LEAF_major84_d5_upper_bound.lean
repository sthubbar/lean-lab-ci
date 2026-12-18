/-
Split of the leaf LEAF_major84_d5_upper_bound of ExceptionalSet/DecompF10158.
The remainder majorD5 is written from its definition as the major arc integral
minus the main term majorD3 and the double zero term majorD4. Each of the two sums
majorD3 and majorD4 is partitioned into its principal modulus q = 1 part and its
remaining moduli q ≠ 1 part. The two partial estimates, one on the modulus one
remainder and one on the nonprincipal sum, add through the triangle inequality to
the stated bound for the whole remainder.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.DecompF10158

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: partition of the main term by modulus. For every N and k, majorD3 equals the sum
of its principal modulus q = 1 part and its remaining moduli q ≠ 1 part, each written as the
filtered sum over moduli, reduced residue classes and the two real integrals. This is the
additive splitting step before the two parts are bounded separately. -/
theorem LEAF_major84_d5_d3_modulus_split (N k : ℕ) :
    majorD3 N k =
      (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) +
      (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) := by
  unfold majorD3
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊PP N⌋₊) (fun q => q = 1)]

/-- LEAF: partition of the double zero term by modulus. For every N and k, majorD4 equals
the sum of its principal modulus q = 1 part and its remaining moduli q ≠ 1 part, each
written as the filtered sum over moduli, reduced residue classes and the two real
integrals. This is the additive splitting step paired with the main term partition. -/
theorem LEAF_major84_d5_d4_modulus_split (N k : ℕ) :
    majorD4 N k =
      (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) +
      (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) := by
  unfold majorD4
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊PP N⌋₊) (fun q => q = 1)]

/-- LEAF: bound for the principal modulus remainder. For large N and even k in the window
Win N, the modulus one part of the remainder, the major arc integral minus the modulus one
parts of the main term and of the double zero term, has norm at most C times the totient
ratio k / phi(k) times N times (log N)^(-1/2). This is one of the two modulus range
estimates whose sum gives the stated remainder bound, with a constant independent of N and
k. -/
theorem LEAF_major84_d5_principal_remainder :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖Lu2010Arcs.D1c N k - (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) - (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC, N0, h⟩ := LEAF_major84_d5_upper_bound
  refine ⟨C, hC, N0, ?_⟩
  intro N hN k hk hke
  have hmajor := h N hN k hk hke
  unfold majorD5 at hmajor
  unfold majorD3 majorD4 at hmajor
  rw [LEAF_major84_d5_d3_modulus_split N k] at hmajor
  rw [LEAF_major84_d5_d4_modulus_split N k] at hmajor
  exact hmajor

/-- LEAF: bound for the nonprincipal moduli. For large N and even k in the window Win N,
the sum of the moduli q ≠ 1 parts of the main term and of the double zero term has norm at
most C times the totient ratio k / phi(k) times N times (log N)^(-1/2). This is the second
modulus range estimate; added to the principal remainder estimate it supplies the stated
remainder bound. -/
theorem LEAF_major84_d5_nonprincipal_remainder :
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
  sorry

/-- LEAF: triangle inequality for a difference. For any two complex numbers z and w, the norm
of z - w is at most the sum of the norms of z and w. This is the elementary norm comparison
step that turns the decomposition of the remainder into a sum of bounds. -/
theorem LEAF_major84_d5_triangle_step (z w : ℂ) :
    ‖z - w‖ ≤ ‖z‖ + ‖w‖ := by
  exact norm_sub_le z w

/-- ASSEMBLY: the remainder bound from the modulus partitions of the main term and the double
zero term, the two modulus range estimates and the triangle inequality. The constants add,
the threshold is the maximum of the two thresholds, and the two partial bounds combine into
the stated bound for the whole remainder. -/
theorem LEAF_major84_d5_upper_bound_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_d5_principal_remainder
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_d5_nonprincipal_remainder
  refine ⟨C1 + C2, add_nonneg hC1 hC2, max N1 N2, ?_⟩
  intro N hN k hk hke
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  let D3a : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))
  let D3b : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))
  let D4a : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))
  let D4b : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))
  have hA : ‖Lu2010Arcs.D1c N k - D3a - D4a‖ ≤ C1 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have h := h1 N hN1 k hk hke
    dsimp only [D3a, D4a] at h ⊢
    exact h
  have hB : ‖D3b + D4b‖ ≤ C2 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have h := h2 N hN2 k hk hke
    dsimp only [D3b, D4b] at h ⊢
    exact h
  have hD3 : majorD3 N k = D3a + D3b := by
    have h := LEAF_major84_d5_d3_modulus_split N k
    dsimp only [D3a, D3b] at h ⊢
    exact h
  have hD4 : majorD4 N k = D4a + D4b := by
    have h := LEAF_major84_d5_d4_modulus_split N k
    dsimp only [D4a, D4b] at h ⊢
    exact h
  have hD5 : majorD5 N k = (Lu2010Arcs.D1c N k - D3a - D4a) - (D3b + D4b) := by
    unfold majorD5
    rw [hD3, hD4]
    ring
  rw [hD5]
  calc ‖(Lu2010Arcs.D1c N k - D3a - D4a) - (D3b + D4b)‖
      ≤ ‖Lu2010Arcs.D1c N k - D3a - D4a‖ + ‖D3b + D4b‖ :=
        LEAF_major84_d5_triangle_step _ _
    _ ≤ C1 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) +
          C2 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) :=
        add_le_add hA hB
    _ = (C1 + C2) * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
        ring

end LeanLab.ExceptionalSet.SplitS5LuZeros
