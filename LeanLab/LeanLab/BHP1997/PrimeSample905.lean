/-
P0069 page 11. Symmetries of the critical line polynomial used in the prime sample bounds.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Thm4Statement

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open scoped BigOperators ComplexConjugate

/-- P0069 page 11. For real coefficients, the norm at negative height equals the norm at
positive height with the conjugate character. -/
theorem norm_dirichlet_sum_neg_eq_star (a : ℕ → ℝ) (S : Finset ℕ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ k ∈ S, (a k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ =
      ‖∑ k ∈ S, (a k : ℂ) * (star χ) (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ := by
  have hpow (k : ℕ) :
      conj ((k : ℂ) ^ Thm4.half (-t)) = (k : ℂ) ^ Thm4.half t := by
    have harg : (k : ℂ).arg ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_ne_zero.symm
    simpa [Thm4.half, Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat] using
      (Complex.cpow_conj (k : ℂ) (Thm4.half (-t)) harg).symm
  rw [← Complex.norm_conj
    (∑ k ∈ S, (a k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t))]
  simp only [map_sum, map_div₀, map_mul, Complex.conj_ofReal, MulChar.star_apply,
    RCLike.star_def, hpow]

/-- P0069 pages 11 and 20. At sufficiently large scales, on the prime supported dyadic
window the principal character of logarithmically bounded modulus acts exactly like the
character modulo one. -/
theorem eventually_principal_prime_sum_eq_mod_one (a : ℝ → ℕ → ℝ) (A : ℝ)
    (hsupport : ∀ x k, ¬ k.Prime → a x k = 0) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ t : ℝ,
      (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (a x k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q) / (k : ℂ) ^ Thm4.half t) =
      (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (a x k : ℂ) * (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half t) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro q hq hqx t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
    Real.rpow_one, Real.norm_of_nonneg (by linarith : 0 ≤ x)] at hx
  have hqfloor : q ≤ ⌊x / 2⌋₊ := Nat.le_floor (hqx.trans (by linarith))
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hp : k.Prime
  · have hqk := hqfloor.trans_lt (Finset.mem_Ioc.mp hk).1
    have hcop : IsUnit (k : ZMod q) := ZMod.isUnit_prime_of_not_dvd hp
      (fun hd => (not_le_of_gt hqk) (Nat.le_of_dvd (by omega) hd))
    have hcop1 : IsUnit (k : ZMod 1) :=
      (ZMod.isUnit_iff_coprime k 1).mpr (Nat.coprime_one_right k)
    rw [MulChar.one_apply hcop, MulChar.one_apply hcop1]
  · simp [hsupport x k hp]

/-- P0069 page 12, displays 3.6 to 3.8. At sufficiently large scales the first two
length constraints of Theorem 4 force both integer factors to exceed one.
Consequently a single admissible three factor product has zero prime coefficients. -/
theorem theorem4_prime_index_not_product {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ {θ ε α₁ α₂ : ℝ},
      0 ≤ ε → θ < 7 / 12 → |α₁ - α₂| < 2 * θ - 1 - ε →
      1 - (α₁ + α₂) < Thm4.gam θ - ε → ∀ {p : ℕ}, p.Prime → ∀ {m n : ℕ} (l : ℕ),
      c * X ^ α₁ < (m : ℝ) → c * X ^ α₂ < (n : ℝ) → m * n * l ≠ p := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop c⁻¹]
    with X hX hpow
  intro θ ε α₁ α₂ hε hθ hbalance hproduct p hp m n l hmX hnX hmul
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hbalance
  have hgam := Thm4.gam_le_two θ
  have hm : 1 / 4 ≤ α₁ := by linarith
  have hn : 1 / 4 ≤ α₂ := by linarith
  have hbase : 1 ≤ c * X ^ (1 / 4 : ℝ) := by
    simpa only [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hpow hc.le
  have hm₂ : 1 < m := by
    exact_mod_cast (hbase.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hm) hc.le)).trans_lt hmX
  have hn₂ : 1 < n := by
    exact_mod_cast (hbase.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hn) hc.le)).trans_lt hnX
  rcases (Nat.dvd_prime hp).mp ⟨l, hmul.symm⟩ with hone | heq
  · exact (ne_of_gt hm₂) (Nat.eq_one_of_mul_eq_one_right hone)
  · exact Nat.not_prime_mul (ne_of_gt hm₂) (ne_of_gt hn₂) (heq ▸ hp)


/-- P0069 page 11. A positive-height sample bound at modulus one gives the same
principal-character bound for both signs and every logarithmically bounded modulus. -/
theorem principal_prime_samples_of_positive_mod_one (a : ℝ → ℕ → ℝ) (A : ℝ)
    (hsupport : ∀ x k, ¬ k.Prime → a x k = 0) (R : ℝ → Finset ℝ → Prop) (M : ℝ → ℝ)
    (hM : ∀ᶠ x : ℝ in Filter.atTop, ∀ S : Finset ℝ, R x S →
      ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (a x k : ℂ) * (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
          (k : ℂ) ^ Thm4.half t‖ ≤ M x) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ, R x S →
        ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (a x k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (σ * t)‖ ≤ M x := by
  filter_upwards [eventually_principal_prime_sum_eq_mod_one a A hsupport, hM] with x hq hpos
  intro q hq₁ hqL σ hσ S hS
  have hsign : σ = -1 ∨ σ = 1 := by simpa using hσ
  refine le_trans ?_ (hpos S hS)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro t _
  rw [hq q hq₁ hqL]
  rcases hsign with rfl | rfl
  · rw [neg_one_mul]
    simpa only [star_one] using norm_dirichlet_sum_neg_eq_star (a x)
      (Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊) (1 : DirichletCharacter ℂ 1) t
  · rw [one_mul]

end LeanLab.BHP1997.LowerSupply795.Recut888
