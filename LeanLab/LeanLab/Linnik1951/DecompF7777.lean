/-
Split of the Fejer arc majorant for FREE-nv-8 task7777.
The route separates the finite Gallagher bound from the infinite limit passage.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_principal_arc_mass491
import LeanLab.Linnik1951.PROVED_fejer_arc_majorant1129

namespace LeanLab.Linnik1951

open Finset MeasureTheory Filter Topology

/-- LEAF: the damping series with weight exp(-p/N) over primes is summable for N at least one. -/
theorem summable_damped_prime_half_F7777 (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) := by
  sorry

/-- LEAF: each principal character coefficient is represented by a real number between zero and exp(-p/N). -/
theorem principal_coeff_F7777 (q N : ℕ) (p : Nat.Primes) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ Real.exp (-((p : ℕ) : ℝ) / N) ∧
      (1 : DirichletCharacter ℂ q) (p : ℕ) * (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) = (c : ℂ) := by
  sorry

/-- LEAF: the finite Gallagher bound with Fejer smoothing gives the required weighted prime pair bound. -/
theorem fejer_finite_F7777 (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hT : 0 < T) (H : ℕ)
    (hH : 1 / T ≤ (H : ℝ)) (c : Nat.Primes → ℝ) (hc0 : ∀ p, 0 ≤ c p)
    (hc1 : ∀ p, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N)) (s : Finset Nat.Primes) :
    (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
        LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤
      Real.pi ^ 2 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
        (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  sorry

/-- LEAF: a uniform finite arc bound passes to the infinite damped prime series by dominated convergence. -/
theorem fejer_arc_limit_F7777 (N : ℕ) (hN : 1 ≤ N) (q : ℕ) (T A : ℝ)
    (c : Nat.Primes → ℝ) (hc0 : ∀ p, 0 ≤ c p)
    (hc1 : ∀ p, c p ≤ Real.exp (-((p : ℕ) : ℝ) / N))
    (hc : ∀ p : Nat.Primes,
      (1 : DirichletCharacter ℂ q) (p : ℕ) * (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) = (c p : ℂ))
    (hfinite : ∀ s : Finset Nat.Primes,
      (∫ z in -T..T, ‖∑ p ∈ s, (c p : ℂ) *
        LeanLab.PNTPort.LargeSieve.e (-((p : ℕ) : ℝ) * z)‖ ^ 2) ≤ A) :
    (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤ A := by
  sorry

/-- Assembly of the exact Fejer arc majorant from the four steps above. -/
theorem fejer_arc_majorant1129_F7777 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 < T → ∀ H : ℕ, 1 / T ≤ (H : ℝ) → (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤ C0 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  refine ⟨Real.pi ^ 2, by positivity, fun N hN q _ T hT H hH => ?_⟩
  choose c hc0 hc1 hc using fun p : Nat.Primes => principal_coeff_F7777 q N p
  apply fejer_arc_limit_F7777 N hN q T _ c hc0 hc1 hc
  intro s
  exact fejer_finite_F7777 N hN T hT H hH c hc0 hc1 s

end LeanLab.Linnik1951
