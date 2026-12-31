import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_offdiag_t372

/-!
Split of the sealed OPEN leaf `leaf_P09_offdiag_expansion_t372` of
KumchevLiu2007. The pointwise algebraic identity expressing the fourth power of
the twisted prime factor polynomial as the equal-product diagonal sum plus the
real part of the strictly off-diagonal double exponential sum is cut into the
square expansion of the polynomial into ordered prime pairs, the fourth-norm
complex expansion, the comparison of a single equal-product term with its norm
square, and the resulting complex diagonal-sum identity.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of `leaf_P09_offdiag_expansion_t372`: the square expansion of
the twisted prime factor polynomial into ordered prime pairs. For a finite set
`S` of primes, a character `χ` and a frequency `t`, the square of
`logPolynomial S (fun p => χ p) t` equals the sum over ordered pairs `x` in
`S ×ˢ S` of the coefficient product times the exponential at the product
`x.1 * x.2`. This uses only `Real.log_mul` and the exponential addition
formula. -/
theorem leaf_P09_offdiag_sq_expansion_t372_p9e4 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (logPolynomial S (fun p => χ p) t) ^ 2 =
      ∑ x ∈ S ×ˢ S,
        (χ x.1 * χ x.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
  sorry

/-- LEAF. Step 2 of `leaf_P09_offdiag_expansion_t372`: the complex expansion of
the fourth power of the norm. For a finite set `S` of primes, a character `χ`
and a frequency `t`, the real number `‖logPolynomial S (fun p => χ p) t‖ ^ 4`,
viewed as a complex number, equals the double sum over `S ×ˢ S` of the
coefficient products and the exponential factors at the two products. This is
the product of the square expansion with its conjugate. -/
theorem leaf_P09_offdiag_norm_fourth_expansion_t372_p9e4 (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ((‖logPolynomial S (fun p => χ p) t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)) := by
  sorry

/-- LEAF. Step 3 of `leaf_P09_offdiag_expansion_t372`: a single equal-product
term of the expanded fourth moment equals the norm square of its coefficient
product. For ordered prime pairs `x` and `y` in `S ×ˢ S` with equal products
`x.1 * x.2 = y.1 * y.2`, uniqueness of prime factorization makes the two prime
pairs equal up to order, so the character factors and exponential arguments
agree and the exponential has unit modulus. -/
theorem leaf_P09_offdiag_diag_term_t372_p9e4 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x y : ℕ × ℕ} (hx : x ∈ S ×ˢ S) (hy : y ∈ S ×ˢ S)
    (heq : x.1 * x.2 = y.1 * y.2) :
    (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
        star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)) =
      ((‖χ x.1 * χ x.2‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- LEAF. Step 4 of `leaf_P09_offdiag_expansion_t372`: the complex diagonal sum
equals the complexification of the real diagonal sum. Keeping only the terms
of the expanded fourth moment with equal products, the double sum over
`S ×ˢ S` is the cast of the real double sum of the norm squares. This follows
termwise from the single equal-product term identity. -/
theorem leaf_P09_offdiag_diag_sum_t372_p9e4 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then
        (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))
      else (0 : ℂ)) =
    (((∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else (0 : ℝ)) : ℝ) : ℂ) := by
  sorry

/-- Assembly of `leaf_P09_offdiag_expansion_t372` from the square expansion,
the fourth-norm complex expansion and the diagonal-sum identity. Splitting the
expanded double sum into its equal-product part and its strictly off-diagonal
part and taking real parts yields the stated identity. -/
theorem leaf_P09_offdiag_expansion_t372_split (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re =
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0 := by
  let Q : Finset (ℕ × ℕ) := S ×ˢ S
  let F : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y =>
    (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
      LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
      star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))
  let offC : ℂ := ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else F x y
  let diagC : ℂ := ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then F x y else (0 : ℂ)
  let diagR : ℝ := ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else (0 : ℝ)
  change offC.re = ‖logPolynomial S (fun p => χ p) t‖ ^ 4 - diagR
  have hexp := leaf_P09_offdiag_norm_fourth_expansion_t372_p9e4 S hS q χ t
  have hsplit : (∑ x ∈ Q, ∑ y ∈ Q, F x y) = diagC + offC := by
    dsimp only [diagC, offC]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : x.1 * x.2 = y.1 * y.2 <;> simp [h]
  have hdiagC : diagC = (diagR : ℂ) := by
    dsimp only [diagC, diagR, Q, F]
    exact leaf_P09_offdiag_diag_sum_t372_p9e4 S hS q χ t
  have hcomplex : ((‖logPolynomial S (fun p => χ p) t‖ ^ 4 : ℝ) : ℂ) =
      (diagR : ℂ) + offC := by
    rw [hexp]
    change (∑ x ∈ Q, ∑ y ∈ Q, F x y) = (diagR : ℂ) + offC
    rw [hsplit, hdiagC]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  rw [hre]
  ring

end

end LeanLab.KumchevLiu2007.BlockSplit628
