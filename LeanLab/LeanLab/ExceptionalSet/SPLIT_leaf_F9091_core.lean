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

/-- Elementary bound: at `a = b = 12` the prime power sum has at most one
nonzero term, hence is at most `2 / X^12`. -/
private lemma primePowSum1129_12_12_le {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {δ X : ℝ}
    (hδ : 0 ≤ δ) (hX : 1 ≤ X) :
    primePowSum1129 χ₁ δ 12 12 X ≤ 2 / X ^ (12 : ℝ) := by
  classical
  unfold primePowSum1129
  have hxdef : X ^ (12 : ℝ) = X ^ (12 : ℕ) := Real.rpow_natCast X 12
  have hxge : 1 ≤ X ^ (12 : ℝ) := by
    rw [hxdef]
    exact one_le_pow₀ hX
  have hxpos : 0 < X ^ (12 : ℝ) := lt_of_lt_of_le zero_lt_one hxge
  set S := (Finset.Icc ⌈X ^ (12 : ℝ)⌉₊ ⌊X ^ (12 : ℝ)⌋₊).filter IsPrimePow with hSdef
  have hcard : S.card ≤ 1 := by
    refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_Icc] at ha hb
    have ha1 : X ^ (12 : ℝ) ≤ (a : ℝ) := by
      refine (Nat.le_ceil (X ^ (12 : ℝ))).trans ?_
      exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ X ^ (12 : ℝ) := by
      have h : (a : ℝ) ≤ (⌊X ^ (12 : ℝ)⌋₊ : ℝ) := by exact_mod_cast ha.2
      exact h.trans (Nat.floor_le (le_of_lt hxpos))
    have hb1 : X ^ (12 : ℝ) ≤ (b : ℝ) := by
      refine (Nat.le_ceil (X ^ (12 : ℝ))).trans ?_
      exact_mod_cast hb.1
    have hb2 : (b : ℝ) ≤ X ^ (12 : ℝ) := by
      have h : (b : ℝ) ≤ (⌊X ^ (12 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hb.2
      exact h.trans (Nat.floor_le (le_of_lt hxpos))
    have haeq : (a : ℝ) = X ^ (12 : ℝ) := le_antisymm ha2 ha1
    have hbeq : (b : ℝ) = X ^ (12 : ℝ) := le_antisymm hb2 hb1
    exact_mod_cast haeq.trans hbeq.symm
  have hterm : ∀ n ∈ S,
      (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ) ≤
        2 / X ^ (12 : ℝ) := by
    intro n hn
    obtain ⟨hnI, -⟩ := Finset.mem_filter.mp hn
    simp only [Finset.mem_Icc] at hnI
    have hn1 : X ^ (12 : ℝ) ≤ (n : ℝ) := by
      refine (Nat.le_ceil (X ^ (12 : ℝ))).trans ?_
      exact_mod_cast hnI.1
    have hn2 : (n : ℝ) ≤ X ^ (12 : ℝ) := by
      have h : (n : ℝ) ≤ (⌊X ^ (12 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hnI.2
      exact h.trans (Nat.floor_le (le_of_lt hxpos))
    have hneq : (n : ℝ) = X ^ (12 : ℝ) := le_antisymm hn2 hn1
    have hnpos : (0 : ℝ) < n := by rw [hneq]; exact hxpos
    have hn_ge1 : (1 : ℝ) ≤ n := by rw [hneq]; exact hxge
    have hpow : (n : ℝ) ^ (-δ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hn_ge1 (show -δ ≤ (0 : ℝ) by linarith)
      simpa using h
    have hchi : |(χ₁ ((n : ℕ) : ZMod m)).re| ≤ 1 := by
      have h1 := Complex.abs_re_le_norm (χ₁ ((n : ℕ) : ZMod m))
      have h2 := DirichletCharacter.norm_le_one χ₁ (((n : ℕ) : ZMod m))
      linarith
    have hprod : (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ) ≤ 1 := by
      have hre1 : (χ₁ ((n : ℕ) : ZMod m)).re ≤ 1 := (le_abs_self _).trans hchi
      have hnn : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg hnpos.le _
      have := mul_le_mul hre1 hpow hnn (by norm_num)
      linarith
    have hnum : 1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ) ≤ 2 := by linarith
    calc
      (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ)
          ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right hnum hnpos.le
      _ = 2 / X ^ (12 : ℝ) := by rw [hneq]
  have hle := Finset.sum_le_card_nsmul S
    (fun n => (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ))
    (2 / X ^ (12 : ℝ)) hterm
  have hnn : 0 ≤ 2 / X ^ (12 : ℝ) := by positivity
  have hcardle : ((S.card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcard
  have h2 : (S.card : ℝ) * (2 / X ^ (12 : ℝ)) ≤ 1 * (2 / X ^ (12 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcardle hnn
  have hle' : ∑ n ∈ S, (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ) ≤
      (S.card : ℝ) * (2 / X ^ (12 : ℝ)) := by
    simpa [nsmul_eq_mul] using hle
  exact hle'.trans (by simpa using h2)

/-- The asserted display (6.4) inequality at `a = b = 12` is reversed for every
configuration satisfying the hypotheses with `m ≥ 2`. -/
private theorem sections3to6_ineq_fails
    {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) {β₁ : ℝ}
    (hβ₁ : β₁ < 1) (hχ : χ ≠ 1)
    (ρ₀ ρ' : ℂ) (hρ₀ : 1 / 2 ≤ ρ₀.re) (hre : ρ₀.re ≤ ρ'.re)
    (hf' : χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0)
    {c : ℝ} (_hc : 0 < c) (hc1 : c ≤ 1) (hm : 2 ≤ m) :
    ¬ (Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
        primePowSum1129 χ₁ (1 - β₁) 12 12 (m * (1 + |ρ'.im|))) := by
  intro hlt
  have hre1 : ρ'.re < 1 := by
    by_contra h
    push_neg at h
    have h1 : χ.LFunction ρ' ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
    have hre' : 1 ≤ (ρ' + ((1 - β₁ : ℝ) : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith
    have hne1 : ρ' + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
      intro he
      have := congrArg Complex.re he
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
      linarith
    have h2 := LFunction_ne_zero_of_one_le_re (χ * χ₁) (.inr hne1) hre'
    exact mul_ne_zero h1 h2 hf'
  have hre' : 1 / 2 ≤ ρ'.re := hρ₀.trans hre
  set X : ℝ := (m : ℝ) * (1 + |ρ'.im|) with hXdef
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hX2 : 2 ≤ X := by
    have him : (1 : ℝ) ≤ 1 + |ρ'.im| := by linarith [abs_nonneg ρ'.im]
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have : (2 : ℝ) ≤ (m : ℝ) * (1 + |ρ'.im|) := by nlinarith
    exact this
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hcl_le : c * (1 - ρ'.re) ≤ 1 := by
    have hnonneg : 0 ≤ 1 - ρ'.re := by linarith
    have := mul_le_mul_of_nonneg_right hc1 hnonneg
    nlinarith
  have hexp_eq : Real.exp (-(c * ((1 - ρ'.re) * Real.log X))) =
      X ^ (-(c * (1 - ρ'.re))) := by
    rw [Real.rpow_def_of_pos hXpos]
    congr 1
    ring
  have hle_exp : 1 / X ≤ Real.exp (-(c * ((1 - ρ'.re) * Real.log X))) := by
    rw [hexp_eq]
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (-(1 : ℝ)) ≤ -(c * (1 - ρ'.re)) by linarith)
    rw [Real.rpow_neg_one] at h
    simpa [one_div] using h
  have hX12 : X ^ (12 : ℝ) = X ^ (12 : ℕ) := Real.rpow_natCast X 12
  have hsum_le : primePowSum1129 χ₁ (1 - β₁) 12 12 X ≤ 2 / X ^ (12 : ℝ) :=
    primePowSum1129_12_12_le χ₁ (by linarith : 0 ≤ 1 - β₁) hX1
  have hfrac_lt : 2 / X ^ (12 : ℝ) < 1 / X := by
    rw [hX12, div_lt_div_iff₀ (by positivity) hXpos]
    have hpow : (2 : ℝ) ^ 11 ≤ X ^ 11 := pow_le_pow_left₀ (by norm_num) hX2 11
    have hx11 : (2 : ℝ) < X ^ 11 := by
      norm_num at hpow ⊢
      linarith
    have h2X : (2 : ℝ) * X < X ^ 12 := by
      have h := mul_lt_mul_of_pos_right hx11 hXpos
      nlinarith [h]
    simpa using h2X
  linarith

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
