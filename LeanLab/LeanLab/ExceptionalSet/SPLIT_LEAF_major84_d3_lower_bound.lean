/-
Split of the leaf LEAF_major84_d3_lower_bound of ExceptionalSet/DecompF10158.
The main term majorD3 is separated into its principal modulus q = 1 contribution
and its nonprincipal moduli q ≠ 1 contribution. The principal contribution is
bounded below by majorScale up to the power saving error, the nonprincipal
contribution is bounded above in norm by the same power saving error, and the two
estimates are combined through the real part of the additive decomposition.
-/
import LeanLab.ExceptionalSet.DecompF10158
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

/-- LEAF: modulus decomposition step. The main term majorD3 is the sum of its
principal modulus q = 1 part and its nonprincipal moduli q ≠ 1 part, written with
the filtered sums over moduli and reduced residue classes. This is the additive
splitting of the double sum before the two pieces are bounded separately. -/
theorem LEAF_major84_d3_modulus_split (N k : ℕ) :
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
  exact LEAF_major84_d5_d3_modulus_split N k

/-- LEAF: principal modulus lower bound step. For large N and even k in the window
Win N, the principal modulus q = 1 part of majorD3 has real part at least
majorScale N k minus C times the power saving N^(1 - 0.00005). This is the main
term estimate for the single modulus one contribution. -/
theorem LEAF_major84_d3_principal_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤
        (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                  (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                  (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                    Lu2010Orth.ee (m * z)) *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))).re := by
  sorry

/-- LEAF: nonprincipal moduli upper bound step. For large N and even k in the window
Win N, the nonprincipal moduli q ≠ 1 part of majorD3 has norm at most C times the
power saving N^(1 - 0.00005). This is the error estimate that is absorbed into the
main term lower bound. -/
theorem LEAF_major84_d3_nonprincipal_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖(∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)))‖ ≤
        C * (N : ℝ) ^ (1 - 0.00005 : ℝ) := by
  sorry

/-- Helper inequality: a lower bound on the real part of P and a norm bound on R
combine into the lower bound on the real part of P + R with the constants added. -/
private theorem d3_lower_combine {P R : ℂ} {S C₁ C₂ : ℝ} {N k : ℕ}
    (hpow : 0 ≤ (N : ℝ) ^ (1 - 0.00005 : ℝ))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP : S - C₁ * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ P.re)
    (hR : ‖R‖ ≤ C₂ * (N : ℝ) ^ (1 - 0.00005 : ℝ))
    (hsplit : majorD3 N k = P + R) :
    S - (C₁ + C₂) * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re := by
  rw [hsplit, Complex.add_re]
  have hRre : -‖R‖ ≤ R.re := by
    have h1 : -R.re ≤ ‖R‖ := (neg_le_abs R.re).trans (Complex.abs_re_le_norm R)
    linarith
  have hC : C₁ * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤
      (C₁ + C₂) * (N : ℝ) ^ (1 - 0.00005 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  linarith

/-- ASSEMBLY: the main term lower bound of majorD3 follows by splitting majorD3
into its principal and nonprincipal modulus parts, applying the two modulus bounds,
and absorbing the nonprincipal norm into the real part through the triangle
inequality. -/
theorem LEAF_major84_d3_lower_bound_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re := by
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := LEAF_major84_d3_principal_lower
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := LEAF_major84_d3_nonprincipal_upper
  refine ⟨C₁ + C₂, by linarith, max N₁ N₂, ?_⟩
  intro N hN k hk hke
  have hN₁ : N₁ ≤ N := le_trans (le_max_left N₁ N₂) hN
  have hN₂ : N₂ ≤ N := le_trans (le_max_right N₁ N₂) hN
  have hP := h₁ N hN₁ k hk hke
  have hR := h₂ N hN₂ k hk hke
  dsimp only at hP hR
  set P : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
    ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
        ∫ t in aa N..bb N,
          (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) with hPdef
  set R : ℂ := (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
    ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
        ∫ t in aa N..bb N,
          (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) with hRdef
  have hP' : majorScale N k - C₁ * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ P.re := by
    rw [hPdef]
    exact hP
  have hR' : ‖R‖ ≤ C₂ * (N : ℝ) ^ (1 - 0.00005 : ℝ) := by
    rw [hRdef]
    exact hR
  have hsplit : majorD3 N k = P + R := by
    rw [hPdef, hRdef]
    exact LEAF_major84_d3_modulus_split N k
  exact d3_lower_combine (Real.rpow_nonneg (Nat.cast_nonneg N) _) hC₁ hC₂ hP' hR' hsplit

end LeanLab.ExceptionalSet.SplitS5LuZeros
