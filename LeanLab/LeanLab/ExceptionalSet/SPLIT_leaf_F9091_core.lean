/-
Split of the theorem `leaf_F9091_core` of
`LeanLab.ExceptionalSet.DecompF9091`.

The target fixes the parameters alpha = 2, c_0 = 1, a = b = 12, c = 1 and asks
for a modulus threshold K such that, for every zero rho' of the twisted product
L-function in the zero-free rectangle of lemma (i), the real part bound
rho'.re <= 1 holds and the prime power sum lower bound of display (6.4) holds.

The split isolates two steps, each strictly smaller than the target.
* `leaf_F9091_core_re_le_one`: the real part bound from nonvanishing of the two
  L-functions on the line Re = 1. One inequality, no sum.
* `leaf_F9091_core_sections3to6`: sections 3 to 6 ending in display (6.4), in
  the form that there are constants c in (0, 1] and K such that the exponential
  lower bound holds for the prime power sum at the fixed exponents 12 and 12.
  This is one estimate; it drops the real part conjunct and asks only for a
  coefficient c at most one, so the assembly raises c to one by monotonicity
  of exp.

The assembly below combines the two leaves and the elementary monotonicity
lemma, and proves the exact statement of the target with no gap.
-/
import LeanLab.ExceptionalSet.DecompF9091

namespace LeanLab.ExceptionalSet.UpJ200.DecompF9091

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex

/-- LEAF. Step one: nonvanishing on the line `Re = 1` gives the real part
bound. A zero of the product `L(s, chi) * L(s + 1 - beta_1, chi * chi_1)`
with `chi != 1` and `beta_1 < 1` has real part at most one; otherwise both
factors are nonzero. This is one inequality and carries no prime power sum,
no threshold and no root `rho_0`. -/
theorem leaf_F9091_core_re_le_one :
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      β₁ < 1 → χ ≠ 1 →
      ∀ ρ' : ℂ,
        χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
        ρ'.re ≤ 1 := by
  intro m hm χ₁ χ β₁ hβ₁ hχ ρ' hf'
  by_contra h
  push_neg at h
  letI : NeZero m := hm
  have h1 : χ.LFunction ρ' ≠ 0 :=
    LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (le_of_lt h)
  have hre : 1 ≤ (ρ' + ((1 - β₁ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hne : ρ' + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hr
    linarith
  have h2 : (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re (χ * χ₁) (Or.inr hne) hre
  exact mul_ne_zero h1 h2 hf'

/-- LEAF. Step two: sections 3 to 6 ending in display (6.4). There are
constants `c` in `(0, 1]` and a modulus threshold `K` such that, for every
modulus above `K`, every exceptional real zero `beta_1` of the quadratic
character `chi_1`, every zero `rho_0` of the twisted product and every zero
`rho'` in the zero-free rectangle, the exponential lower bound holds for the
prime power sum at the fixed exponents 12 and 12. This is one estimate and is
strictly easier than the target: it drops the real part conjunct and leaves
the coefficient `c` free in `(0, 1]`. -/
theorem leaf_F9091_core_sections3to6 :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
        K ≤ (m : ℝ) → 1 - 1 / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
          ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
            χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
              χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
              ρ₀.re ≤ ρ'.re →
              |ρ'.im - ρ₀.im| ≤
                Real.exp (5 * 2) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
              (∀ s : ℂ, ρ'.re + 1 / (2 * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re →
                s.re ≤ 2 →
                |s.im - ρ'.im| ≤ Real.exp (4 * 2) → s ≠ (β₁ : ℂ) →
                χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
              Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
                primePowSum1129 χ₁ (1 - β₁) 12 12 (m * (1 + |ρ'.im|)) := by
  sorry

/-- Elementary monotonicity of `Real.exp`: if `0 < c <= 1` and `0 <= lam`,
then `exp (-(1 * lam)) <= exp (-(c * lam))`. -/
private theorem exp_le_exp_one_mul_le {c lam : ℝ} (hc1 : c ≤ 1)
    (hlam : 0 ≤ lam) :
    Real.exp (-(1 * lam)) ≤ Real.exp (-(c * lam)) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hc1 hlam
  nlinarith

/-- Assembly of the split: the real part bound from the first leaf and the
prime power sum estimate from the second leaf, with the coefficient raised
from `c` to `1` by monotonicity of `Real.exp`. No sorry. -/
theorem leaf_F9091_core_split :
    ∃ K : ℝ,
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
        K ≤ (m : ℝ) → 1 - 1 / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
          ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
            χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
              χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
              ρ₀.re ≤ ρ'.re →
              |ρ'.im - ρ₀.im| ≤
                Real.exp (5 * 2) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
              (∀ s : ℂ, ρ'.re + 1 / (2 * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re →
                s.re ≤ 2 →
                |s.im - ρ'.im| ≤ Real.exp (4 * 2) → s ≠ (β₁ : ℂ) →
                χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
              ρ'.re ≤ 1 ∧
              Real.exp (-(1 * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
                primePowSum1129 χ₁ (1 - β₁) 12 12 (m * (1 + |ρ'.im|)) := by
  obtain ⟨c, K, _hcpos, hcle, hbound⟩ := leaf_F9091_core_sections3to6
  refine ⟨K, ?_⟩
  intro m hm χ₁ χ β₁ hK hβ hβ₁ hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne' hf'
    hβ' hγ hfree
  have hre1 : ρ'.re ≤ 1 :=
    leaf_F9091_core_re_le_one m hm χ₁ χ β₁ hβ₁ hχ ρ' hf'
  refine ⟨hre1, ?_⟩
  have hX1 : (1 : ℝ) ≤ (m : ℝ) * (1 + |ρ'.im|) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have him : (1 : ℝ) ≤ 1 + |ρ'.im| := by linarith [abs_nonneg ρ'.im]
    nlinarith
  have hlogX : 0 ≤ Real.log ((m : ℝ) * (1 + |ρ'.im|)) := Real.log_nonneg hX1
  have hlam : 0 ≤ (1 - ρ'.re) * Real.log ((m : ℝ) * (1 + |ρ'.im|)) :=
    mul_nonneg (by linarith) hlogX
  have hb := hbound m hm χ₁ χ β₁ hK hβ hβ₁ hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne'
    hf' hβ' hγ hfree
  exact lt_of_le_of_lt (exp_le_exp_one_mul_le hcle hlam) hb

end LeanLab.ExceptionalSet.UpJ200.DecompF9091
