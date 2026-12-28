import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_fourth_moment

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step one, the conductor one character is trivial: at modulus one
the ring ZMod one has a single element, so every Dirichlet character at level
one takes the value one on every natural number. This removes the character
from the prime polynomial in the conductor one case. -/
theorem leaf_principal_character_eq_one (q : ℕ) (hq : q = 1)
    (χ : DirichletCharacter ℂ q) : ∀ p : ℕ, χ p = 1 := by
  sorry

/-- LEAF. Step two, the fourth power decomposition: the band integral of the
fourth power of the untwisted prime polynomial equals the band integral of the
diagonal count of ordered prime pairs with equal product plus the band integral
of the real part of the off-diagonal double exponential sum over ordered pairs
of ordered prime pairs with unequal products. -/
theorem leaf_principal_integral_decomposition (X B ε : ℝ) :
    let Y := windowY X ε
    let P := Real.log X ^ B
    let T := highCutoff Y P
    let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
    (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial S (fun _ => (1 : ℂ)) t‖ ^ 4)
    = (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0))
      + (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) := by
  sorry

/-- LEAF. Step three, the diagonal estimate: pairs of ordered prime pairs with
equal product contribute a constant count, and unique factorization bounds
each such count by twice the square of the number of primes in the factor
support. Since the band has length at most four times the high cutoff,
Chebyshev prime counting puts the diagonal band integral at most half of the
target budget eventually. -/
theorem leaf_principal_diagonal_integral (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0))
      ≤ Y * P ^ (-12 : ℤ) / 2 := by
  sorry

/-- LEAF. Step four, the off-diagonal analytic core: for B at least one tenth
the band integral of the real part of the off-diagonal double exponential sum
is at most half of the target budget eventually. This is the oscillating part:
smooth the prime endpoints on scale P to the minus thirty second, localize the
zero ordinates near the frequency with an explicit formula, and bound the
count in the high strip by a zero free region. -/
theorem leaf_principal_offdiagonal_integral (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε)
    (hB10 : 1 / 10 ≤ B) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re)
      ≤ Y * P ^ (-12 : ℤ) / 2 := by
  sorry

/-- Assembly of the conductor one fourth-moment bound from the four leaves:
the small B range uses the proved small B estimate, and the large B range
combines the character triviality, the band integral decomposition, and the
diagonal and off-diagonal band bounds. -/
theorem leaf_factor_fourth_moment_principal_split (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → q = 1 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · filter_upwards [factor_fourth_moment_small_B_t12874 B ε _hB hsmall _hε] with X hX
    intro Y P T _ q _ _ _ χ _
    exact hX q χ
  · have hB10 : (1 / 10 : ℝ) ≤ B := le_of_not_gt hsmall
    filter_upwards [leaf_principal_diagonal_integral B ε _hB _hε,
      leaf_principal_offdiagonal_integral B ε _hB _hε hB10] with X hdiag hoff
    intro Y P T _ q _ _ hq1 χ _
    have hpoly : (fun p : ℕ => χ p) = fun _ : ℕ => (1 : ℂ) :=
      funext (leaf_principal_character_eq_one q hq1 χ)
    have hdec := leaf_principal_integral_decomposition X B ε
    dsimp only at hdec hdiag hoff
    rw [hpoly, hdec]
    have hhalf : (Y * P ^ (-12 : ℤ)) / 2 + (Y * P ^ (-12 : ℤ)) / 2 = Y * P ^ (-12 : ℤ) := by
      ring
    exact (add_le_add hdiag hoff).trans hhalf.le

end

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
