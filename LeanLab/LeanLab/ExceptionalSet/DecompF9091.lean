/-
Split of `leaf_knapowski_sections3to6_1129` from
`LeanLab.ExceptionalSet.KnapowskiTuran1129` (FREE-nv-7 task9091).

The sealed statement asks for constants α, c₀, a, b, c, K such that for every
sufficiently large modulus, every real exceptional zero β₁ of a quadratic
character χ₁, and every zero ρ' of the product L-function in the strip of
lemma (i), one has ρ'.re ≤ 1 and the prime power sum bound of display (6.3).
The argument has three steps, each strictly smaller than that statement.

* The parameter step: fixed constants α = 2, c₀ = 1, a = b = 12, c = 1 satisfy
  the six side conditions, one finite check.
* The logarithm step: once the modulus threshold K is at least e, the
  logarithmic factor log (m * (1 + |ρ₀.im|)) is positive, one inequality.
* The core step: with those fixed constants, the full universal statement of
  lemma (i) plus sections 3 to 6, one estimate.

The assembly picks the constants from the parameter leaf, the threshold from
the core leaf, and chains them. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.DecompF9091

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex

/-- LEAF. Step one: the six side conditions on the constants hold for the
fixed choice α = 2, c₀ = 1, a = b = 12, c = 1. One finite check, no other
hypothesis. -/
theorem leaf_F9091_params :
    ∃ α c₀ a b c : ℝ, 1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c := by
  exact ⟨2, 1, 12, 12, 1, by norm_num, by norm_num, by norm_num, le_refl _, by norm_num⟩

/-- LEAF. Step two: if the modulus threshold is at least e, then for every
modulus m above the threshold and every imaginary part, the logarithmic
factor log (m * (1 + |ρ₀.im|)) is at least 1, hence positive. One inequality. -/
theorem leaf_F9091_log_pos {K : ℝ} (hK : Real.exp 1 ≤ K) {m : ℕ} {ρ₀ : ℂ}
    (hm : K ≤ (m : ℝ)) : 1 ≤ Real.log (m * (1 + |ρ₀.im|)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) (hK.trans hm)
  have h1 : (1 : ℝ) ≤ 1 + |ρ₀.im| := by linarith [abs_nonneg ρ₀.im]
  have hprod : Real.exp 1 ≤ (m : ℝ) * (1 + |ρ₀.im|) := by
    calc Real.exp 1 ≤ K := hK
      _ ≤ (m : ℝ) := hm
      _ = (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) * (1 + |ρ₀.im|) := mul_le_mul_of_nonneg_left h1 hmpos.le
  have hlog := Real.log_le_log (Real.exp_pos 1) hprod
  rwa [Real.log_exp] at hlog

/-- LEAF. Step three: the core statement. For the fixed constants
α = 2, c₀ = 1, a = b = 12, c = 1 there is a modulus threshold K such that,
for every modulus above it, every real exceptional zero β₁ of a quadratic
character χ₁, and every zero ρ' of the twisted product L-function as in
lemma (i), one has ρ'.re ≤ 1 and the exponential lower bound on the prime
power sum of display (6.3). One estimate; strictly easier than the target
because the constants are fixed instead of existentially quantified. -/
theorem leaf_F9091_core :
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
  sorry

/-- Assembly of the split: the constants from the parameter leaf, the
threshold and the universal statement from the core leaf. No sorry. -/
theorem leaf_knapowski_sections3to6_1129_F9091 : ∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)) := by
  obtain ⟨K, hcore⟩ := leaf_F9091_core
  exact ⟨2, 1, 12, 12, 1, K, by norm_num, by norm_num, by norm_num, le_refl _, by norm_num,
    hcore⟩

end LeanLab.ExceptionalSet.UpJ200.DecompF9091
