import LeanLab.Cai2002.SPLIT_leaf_split118_wu_R2_nonprincipal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: unfold the definition of the nonprincipal character norm for a positive modulus
into an explicit norm of the filtered sum over l and over all Dirichlet characters. -/
theorem leaf_r2_inner_unfold (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a : ℕ) (hq : 1 ≤ q) :
    wuR2Inner g L z h q a =
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  sorry

open Classical in
/-- LEAF: split a sum over all Dirichlet characters into the conductor-at-most-R part
and the conductor-greater-than-R part, with the principal character discarded from both. -/
theorem leaf_r2_inner_char_split (q R : ℕ) (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else F χ)) =
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else F χ)) +
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else F χ)) := by
  sorry

/-- LEAF: distribute the scalar weight and split the sum over l into two sums, one for
each side of the character partition. -/
theorem leaf_r2_inner_outer_split (L q : ℕ) (g : ℕ → ℝ) (A B : ℕ → ℂ) :
    (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * (A l + B l)) =
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * A l) +
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * B l) := by
  sorry

/-- LEAF: the triangle inequality for the norm of a sum of two complex numbers. -/
theorem leaf_r2_inner_norm_triangle (A B : ℂ) : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := by
  sorry

open Classical in
/-- The target estimate assembled from the four leaves: unfold the quantity, split each
character sum at the conductor cutoff R, split the outer sum, and apply the triangle
inequality. -/
theorem leaf_r2_inner_decomp_split :
    ∀ (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a R : ℕ), 1 ≤ q →
      wuR2Inner g L z h q a ≤
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ R < χ.conductor then 0 else
                conj (χ (a : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ χ.conductor ≤ R then 0 else
                conj (χ (a : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  intro g L z h q a R hq
  rw [leaf_r2_inner_unfold g L z h q a hq]
  have hchar : ∀ l : ℕ,
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) =
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) +
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) := by
    intro l
    exact leaf_r2_inner_char_split q R
      (fun χ => conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
  have hsum :
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) =
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ R < χ.conductor then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) +
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ χ.conductor ≤ R then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) := by
    rw [← leaf_r2_inner_outer_split L q g
      (fun l => ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))
      (fun l => ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))]
    refine Finset.sum_congr rfl ?_
    intro l hl
    rw [hchar l]
  rw [hsum]
  exact leaf_r2_inner_norm_triangle _ _

end LeanLab.Cai2002
