/-
Split of the major-arc Fourier estimate for MMS https://arxiv.org/abs/1610.02017v2.
The wheel-normalized mean estimate and the lcm normalization reduction are kept
separate. The latter is already available in the imported target module.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp420d

namespace LeanLab.Ternary.MMS.Task420
open Finset

/-- LEAF: The wheel-normalized smoothed Fourier estimate on a rational frequency.
This is the main analytic estimate for the wheel class. Its main term uses the whole
wheel class and the wheel totient, without the lcm factor or the coprime restriction
that occur in the final major-arc statement. -/
theorem major_arc_wheel_mean_bound
    (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → (q : ℝ) < Real.log x ^ (5 * A) →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((Task379.referenceMean x / Real.log x *
              (wheel x / (wheel x).totient) : ℝ) : ℂ) *
          ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x]),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  sorry

/-- LEAF: The lcm-normalized main term differs from the wheel-normalized main term
by the stated small amount. This isolates the arithmetic change from the wheel to the
least common multiple and the removal of terms not coprime to q. -/
theorem major_arc_lcm_reduction_bound
    (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ q : ℕ, 0 < q →
        (q : ℝ) < Real.log x ^ (5 * A) →
        ‖((Task379.referenceMean x / Real.log x *
              ((Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient) : ℝ) : ℂ) *
          ∑ n ∈ ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter (fun n => Nat.Coprime n q),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((Task379.referenceMean x / Real.log x *
              (wheel x / (wheel x).totient) : ℝ) : ℂ) *
          ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x]),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  exact major_arc_reduction θ hθ hθ1 ε hε hε1 A hA

/-- LEAF: The triangle inequality combines the wheel-normalized estimate with the
lcm-normalization reduction. This is the final algebraic step of the argument. -/
theorem major_arc_triangle (A B C : ℂ) :
    ‖A - B‖ ≤ ‖A - C‖ + ‖C - B‖ := by
  have h := norm_add_le (A - B) (B - C)
  rw [show (A - B) + (B - C) = A - C by ring, norm_neg] at h
  exact h

/-- The major-arc Fourier estimate assembled from the wheel-normalized estimate and
the lcm-normalization reduction. -/
theorem major_arc_prop51_F6386 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → (q : ℝ) < Real.log x ^ (5 * A) →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((Task379.referenceMean x / Real.log x *
              ((Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient) : ℝ) : ℂ) *
          ∑ n ∈ ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter (fun n => Nat.Coprime n q),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  intro η hη
  obtain ⟨X₁, hX₁⟩ :=
    major_arc_wheel_mean_bound θ hθ hθ1 ε hε hε1 A hA (η / 2) (by linarith)
  obtain ⟨X₂, hX₂⟩ :=
    major_arc_lcm_reduction_bound θ hθ hθ1 ε hε hε1 A hA (η / 2) (by linarith)
  refine ⟨max X₁ X₂, ?_⟩
  intro x hx c hc γ a q hq0 hgcd hqs hqbound happrox
  have hx₁ : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx₂ : X₂ ≤ x := (le_max_right _ _).trans hx
  have h₁ := hX₁ x hx₁ c hc γ a q hq0 hgcd hqs hqbound happrox
  have h₂ := hX₂ x hx₂ c hc γ q hq0 hqs
  calc
    ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((Task379.referenceMean x / Real.log x *
              ((Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient) : ℝ) : ℂ) *
          ∑ n ∈ ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter (fun n => Nat.Coprime n q),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((Task379.referenceMean x / Real.log x *
              (wheel x / (wheel x).totient) : ℝ) : ℂ) *
          ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x]),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ +
        ‖((Task379.referenceMean x / Real.log x *
              (wheel x / (wheel x).totient) : ℝ) : ℂ) *
          ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x]),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((Task379.referenceMean x / Real.log x *
              ((Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient) : ℝ) : ℂ) *
          ∑ n ∈ ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter (fun n => Nat.Coprime n q),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ := by
      exact major_arc_triangle _ _ _
    _ ≤ η / 2 * x ^ θ / ((wheel x).totient * Real.log x) +
        η / 2 * x ^ θ / ((wheel x).totient * Real.log x) := by
      exact add_le_add h₁ (by simpa [norm_neg] using h₂)
    _ = η * x ^ θ / ((wheel x).totient * Real.log x) := by ring

end LeanLab.Ternary.MMS.Task420
