import LeanLab.LPZ2007.PrimeExplicitWindow839

/-!
Pintz 2018 page 14 Lemma 4.15 and page 23 display 8.6.
The nonprincipal prime window takes the half-weighted Davenport formula as a premise.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped ArithmeticFunction.vonMangoldt

/-- The nonprincipal prime window in the endpoint argument of Pintz display 8.6.
Subtracting the two integer formulas cancels the low reciprocal term. -/
theorem pintz_nonprincipal_prime_window_of_half869
    (hhalf :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        ∀ n : ℕ, 2 ≤ n →
        ‖((∑ m ∈ Finset.range n,
            (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
            (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) +
          (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
          ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
          D * ((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 +
            Real.log q + Real.log n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      4 ≤ X → q ≤ X → χ.IsPrimitive → χ ≠ 1 → ∀ (a b : ℕ),
      2 ≤ a → a ≤ b → b ≤ X → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ √(X : ℝ)) →
      ‖(∑ m ∈ Ioc a b, if m.Prime then (Λ m : ℂ) * χ (m : ZMod q) else 0) +
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < √(X : ℝ)),
          ((analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)‖ ≤
        C * √(X : ℝ) * Real.log X ^ 2 := by
  apply eq25_nonprincipal_prime_explicit_window839
  obtain ⟨D, hD, hformula⟩ := hhalf
  refine ⟨D + 1, by positivity, ?_⟩
  intro q _ χ hprim hχ T hT Z hZ n hn
  let f (m : ℕ) : ℂ := (Λ m : ℂ) * χ (m : ZMod q)
  let U := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
    (analyticOrderNatAt χ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ
  let V := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
    (analyticOrderNatAt χ.LFunction ρ : ℂ) / ρ
  let E := (n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 + Real.log q + Real.log n
  let a := (∑ m ∈ range n, f m) + (1 / 2 : ℂ) * f n + U - V
  have hsum : ‖a‖ ≤ D * E := by
    simpa only [a, f, U, V, E, mul_assoc] using hformula q χ hprim hχ T hT Z hZ n hn
  have hqn : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : Real.log n ≤ E := by
    have hp : 0 ≤ (n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 := by positivity
    dsimp [E]
    linarith [Real.log_nonneg hqn]
  have hend : ‖(1 / 2 : ℂ) * f n‖ ≤ Real.log n / 2 := by
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    norm_num only [norm_div, norm_one, Complex.norm_ofNat]
    have h := mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod q))
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
  change ‖(∑ m ∈ range (n + 1), f m) + U - V‖ ≤ (D + 1) * E
  rw [sum_range_succ, show (∑ m ∈ range n, f m) + f n + U - V =
    a + (1 / 2 : ℂ) * f n by dsimp [a]; ring]
  exact (norm_add_le _ _).trans ((add_le_add hsum hend).trans (by
    linarith [Real.log_nonneg hn₁]))


end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_nonprincipal_prime_window_of_half869
