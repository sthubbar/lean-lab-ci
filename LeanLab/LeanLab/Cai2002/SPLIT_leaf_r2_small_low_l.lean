import LeanLab.Cai2002.SPLIT_leaf_r2_small_conductor

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: The half-power cutoff is computed with natural-number division in its exponent,
so its floor is the constant one. -/
theorem leaf_r2_small_low_l_half_floor (x : ℝ) :
    ⌊x ^ (1 / 2)⌋₊ = 1 := by
  have h : (1 : ℕ) / 2 = 0 := by norm_num
  have h₁ : x ^ ((1 : ℕ) / 2 : ℕ) = 1 := by
    rw [h]
    simp
  have h₂ : ⌊(x ^ ((1 : ℕ) / 2 : ℕ) : ℝ)⌋₊ = 1 := by
    rw [h₁]
    <;> norm_num [Nat.cast_one]
  simpa [h] using h₂

/-- LEAF: A nonprincipal character modulo a positive modulus has conductor strictly greater
than one. -/
theorem leaf_r2_small_low_l_conductor (q : ℕ) (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    1 < χ.conductor := by
  haveI : NeZero q := ⟨by omega⟩
  have hne : χ.conductor ≠ 1 := by
    intro h
    exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)
  have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  omega

open Classical in
/-- LEAF: Every character term below the cutoff vanishes: principal characters use the first
branch and nonprincipal characters exceed the cutoff after it is reduced to one. -/
theorem leaf_r2_small_low_l_character_sum
    (x : ℝ) (q : ℕ) (F : DirichletCharacter ℂ q → ℂ)
    (hcut : ⌊x ^ (1 / 2)⌋₊ = 1)
    (hcond : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → 1 < χ.conductor) :
    (∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else F χ)) = 0 := by
  refine Finset.sum_eq_zero (fun χ _ => ?_)
  by_cases hχ : χ = 1
  · exact if_pos (Or.inl hχ)
  · have hlt : (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor := by
      rw [hcut]
      exact hcond χ hχ
    exact if_pos (Or.inr hlt)

/-- LEAF: The right-hand side with unit constant is nonnegative once x is at least three and
q is positive. -/
theorem leaf_r2_small_low_l_rhs_nonneg (x θ A : ℝ) (q : ℕ)
    (hx : 3 ≤ x) (hq : 1 ≤ q) :
    0 ≤ x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxpow : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hlogpow : 0 < Real.log x ^ (A + 1) := Real.rpow_pos_of_pos hlogpos (A + 1)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq2 : 0 < (q : ℝ) ^ 2 := by positivity
  positivity

open Classical in
/-- Assembly: the character sum is identically zero, so the weighted norm vanishes and the
nonnegative right-hand side with unit constants completes the estimate. -/
theorem leaf_r2_small_low_l_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  refine ⟨1, by norm_num, 1, by norm_num, 3, le_rfl, ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hsum : (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
      (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [leaf_r2_small_low_l_character_sum x q
      (fun χ => conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
            z q < ((l * n : ℕ) : ℝ) ∧
              ((l * n : ℕ) : ℝ) ≤ z q + h q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
      (leaf_r2_small_low_l_half_floor x)
      (fun χ hχ => leaf_r2_small_low_l_conductor q hq χ hχ)]
    simp
  rw [hsum, norm_zero, mul_zero]
  simpa using leaf_r2_small_low_l_rhs_nonneg x θ A q (by linarith) hq

end LeanLab.Cai2002
