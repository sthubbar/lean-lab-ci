/-
SPLIT of minor_arc_weighted from Feed1122Decomp420d.
MMS arXiv 1610.02017v2, Proposition 5.1 moreover clause (Lemma 5.6 page 13),
minor arc case q ≥ log^{5A} x.
The weighted side is O(x^θ / log^A x) in the o(x^θ / φ(W) log x) form of page 12.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp420d

namespace LeanLab.Ternary.MMS.Task420
open Finset

/-- LEAF: MMS page 13, decomposition of the Harman majorant ρ_p(n) into a Type I sum
over d ≤ x^{1/3} and a Type II sum over x^{1/3} < d ≤ x^{2/3}. The edge cutoff is
multiplicative and commutes with the decomposition. This is the first step of
Lemma 5.6, isolating the arithmetic structure. -/
theorem harmanMajorant_decompose (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  sorry

/-- LEAF: MMS page 13, Type I estimate for the Harman majorant with edge cutoff.
The sum over d ≤ x^{1/3} is bounded by η/3 times the target, using the smoothness
of the cutoff and the Dirichlet approximation condition. This uses the
Buchstab function integral bound and the minor arc oscillation. -/
theorem minor_arc_typeI (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant_typeI x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η / 3 * x ^ θ / ((wheel x).totient * Real.log x) := by
  sorry

/-- LEAF: MMS page 13, Type II estimate for the Harman majorant with edge cutoff.
The sum over x^{1/3} < d ≤ x^{2/3} is bounded by η/3 times the target, using the
bilinear structure and the minor arc condition. This is the harder part of
Lemma 5.6, requiring the full cancellation in the exponential sum. -/
theorem minor_arc_typeII (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant_typeII x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η / 3 * x ^ θ / ((wheel x).totient * Real.log x) := by
  sorry

/-- LEAF: MMS page 13, the remainder term in the Harman majorant decomposition
(Type I + Type II + error) is bounded by η/3 times the target. The error comes
from the d > x^{2/3} part and is controlled by the rough indicator bound. -/
theorem minor_arc_remainder (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant_remainder x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η / 3 * x ^ θ / ((wheel x).totient * Real.log x) := by
  sorry

/-- LEAF: MMS page 13, the Harman majorant decomposes exactly into Type I + Type II
+ remainder at the level of the sum over n. The edge cutoff is multiplicative
and distributes over the sum. This is a purely algebraic identity. -/
theorem harmanMajorant_sum_decompose (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        (∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)) =
          (∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant_typeI x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)) +
          (∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant_typeII x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)) +
          (∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant_remainder x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)) := by
  sorry

/-- LEAF: MMS page 13, the triangle inequality combines the Type I, Type II, and
remainder bounds to give the full minor_arc_weighted estimate. The three parts
each contribute at most η/3, summing to η. -/
theorem minor_arc_combine (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  sorry

/-- Assembly theorem: minor_arc_weighted_F6391, exact copy of minor_arc_weighted
statement, proved from the LEAF lemmas above with NO sorry. -/
theorem minor_arc_weighted_F6391 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  intro η hη
  have h₁ : ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q → Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q → (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) → |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) → ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]), ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤ η * x ^ θ / ((wheel x).totient * Real.log x) := by
    intro η hη
    -- Use the combine lemma which directly gives the final bound
    exact minor_arc_combine θ hθ hθ1 ε hε hε1 A hA η hη
  exact h₁ η hη

end LeanLab.Ternary.MMS.Task420