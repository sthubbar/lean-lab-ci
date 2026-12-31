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

private theorem logPoly_sq_pairs_p9e4k2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (t : ℝ) :
    (logPolynomial S c t) ^ 2 =
      ∑ x ∈ S ×ˢ S,
        c x.1 * c x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
  unfold logPolynomial
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).ne_zero
  rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
  ring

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
  exact logPoly_sq_pairs_p9e4k2 S hS (fun p => χ p) t

private theorem logPoly_norm_fourth_expand_p9e4k2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (t : ℝ) :
    ((‖logPolynomial S c t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        (c x.1 * c x.2) * star (c y.1 * c y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)) := by
  let z := logPolynomial S c t
  have hz2 := logPoly_sq_pairs_p9e4k2 S hS c t
  have hkey : ((‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 2 * star (z ^ 2) := by
    have hm := (Complex.mul_conj' (z ^ 2)).symm
    rw [norm_pow] at hm
    rw [show star (z ^ 2) = (starRingEnd ℂ) (z ^ 2) from rfl]
    rw [show ((‖z‖ ^ 4 : ℝ) : ℂ) = (((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) by push_cast; ring]
    rw [hm]
  rw [hkey, hz2]
  rw [star_sum]
  simp_rw [star_mul]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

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
  exact logPoly_norm_fourth_expand_p9e4k2 S hS (fun p => χ p) t

private lemma term_diag_eq_p9e4k2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) {x y : ℕ × ℕ} (hx : x ∈ S ×ˢ S) (hy : y ∈ S ×ˢ S)
    (heq : x.1 * x.2 = y.1 * y.2) (t : ℝ) :
    (c x.1 * c x.2) * star (c y.1 * c y.2) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
        star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)) =
      ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) := by
  have hxS := Finset.mem_product.mp hx
  have hyS := Finset.mem_product.mp hy
  have hpr := prime_mul_eq_prime_mul_x4f9 (hS x.1 hxS.1) (hS x.2 hxS.2)
    (hS y.1 hyS.1) (hS y.2 hyS.2) heq
  have huv : c y.1 * c y.2 = c x.1 * c x.2 := by
    rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, mul_comm]
  have hey : LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t) =
      LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
    rw [heq]
  rw [huv, hey]
  have hu : (c x.1 * c x.2) * star (c x.1 * c x.2) =
      ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star (c x.1 * c x.2) = (starRingEnd ℂ) (c x.1 * c x.2) from rfl,
      Complex.mul_conj']
    push_cast
    ring
  have he : LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
      star (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)) = 1 := by
    rw [show star (LeanLab.PNTPort.LargeSieve.e _) =
      (starRingEnd ℂ) (LeanLab.PNTPort.LargeSieve.e _) from rfl,
      Complex.mul_conj']
    rw [LeanLab.PNTPort.LargeSieve.norm_e]
    norm_num
  calc (c x.1 * c x.2) * star (c x.1 * c x.2) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
        star (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t))
      = ((c x.1 * c x.2) * star (c x.1 * c x.2)) *
          (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
            star (LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t))) := by
          ring
    _ = ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) * 1 := by rw [hu, he]
    _ = ((‖c x.1 * c x.2‖ ^ 2 : ℝ) : ℂ) := mul_one _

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
  exact term_diag_eq_p9e4k2 S hS (fun p => χ p) hx hy heq t

private theorem diag_sum_aux_p9e4k2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then
        (c x.1 * c x.2) * star (c y.1 * c y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))
      else (0 : ℂ)) =
    (((∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then ‖c x.1 * c x.2‖ ^ 2 else (0 : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : x.1 * x.2 = y.1 * y.2
  · simp only [if_pos h]
    exact term_diag_eq_p9e4k2 S hS c hx hy h t
  · simp [h]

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
  exact diag_sum_aux_p9e4k2 S hS (fun p => χ p) t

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
